module

public import B0013.Game
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

@[expose] public section

namespace B0013
open Statements Finset

variable {K L : ClauseSet} {ps : List Block} {a b : Assignment}
  {c : Clause} {l : Literal} {d : ℕ}

theorem card_le_pow_of_cross {ι α : Type} [DecidableEq α] (I : Finset ι) (A B : ι → Finset α)
    (p h : ℕ) (small : ∀ i ∈ I, (A i).card ≤ p) (hB : ∀ i ∈ I, (B i).card ≤ h)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∃ l ∈ B i, l ∈ A j) :
    I.card ≤ (h+1)^p := by
  classical
  induction p generalizing I A with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨l, _, hl⟩ := cross j hj i hi ne
    have := card_pos.mpr (show (A i).Nonempty from ⟨l, hl⟩)
    have := small i hi
    omega
  | succ p ih =>
    rcases I.eq_empty_or_nonempty with e|⟨i, hi⟩
    · simp [e]
    let branch (l : α) := I.filter fun j => l ∈ A j
    have each (l : α) (_ : l ∈ B i) : (branch l).card ≤ (h+1)^p := by
      refine ih (branch l) (fun j => (A j).erase l) ?_ ?_ ?_ ?_
      · intro j hj
        have m := mem_filter.mp hj
        have := card_erase_add_one m.2
        have := small j m.1
        omega
      · exact fun j hj => hB j (mem_filter.mp hj).1
      · exact fun j hj => (own j (mem_filter.mp hj).1).mono_left (erase_subset ..)
      intro j hj k hk ne
      obtain ⟨t, mt, kt⟩ := cross j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 ne
      have avoid := disjoint_left.mp (own j (mem_filter.mp hj).1) (mem_filter.mp hj).2
      exact ⟨t, mt, mem_erase.mpr ⟨fun e => avoid (e ▸ mt), kt⟩⟩
    have sub : I.erase i ⊆ (B i).biUnion branch := by
      intro j hj
      obtain ⟨ne, mem⟩ := mem_erase.mp hj
      obtain ⟨l, ml, jl⟩ := cross i hi j mem ne
      exact mem_biUnion.mpr ⟨l, ml, mem_filter.mpr ⟨mem, jl⟩⟩
    have le := (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ each).trans
      (Nat.mul_le_mul_right _ (hB _ hi)))
    have pos : 0 < (h+1)^p := Nat.pow_pos (by omega)
    rw [pow_succ', Nat.add_mul, one_mul]
    have := card_erase_add_one hi
    omega

def front (p : Block) (ps : List Block) (c : Clause) :=
  c.toFinset.filter fun l => l.1 ∈ p.2 ∪ scope ps

def base (p : Block) (ps : List Block) (R : ClauseSet) :=
  (p.2 ∪ exist ps) ∪ vars R

def blockers (p : Block) (ps : List Block) (R : ClauseSet) (c : Clause) :=
  ((base p ps R) ×ˢ (univ : Finset Bool)) \ front p ps c

theorem exists_blocker {p : Block} {y x : Assignment} {R : ClauseSet}
    (small : R ⊆ K) (loss : Lose R ps (step a p y x))
    (good : ¬ Lose (K.erase c) ps (step a p y x))
    (hfalse : ∀ e ∈ K, ∃ z, ¬ Holds e z ∧ AgreeOff (· ∈ p.2 ∪ scope ps) (put a p.1 y) z)
    (e : Clause) (he : e ∈ K) (ne : e ≠ c) :
    ∃ l ∈ blockers p ps R c, l ∈ front p ps e := by
  by_contra! no
  obtain ⟨z, dead, agree⟩ := hfalse e he
  let D := scope ps \ base p ps R
  have free : Disjoint D (exist ps) :=
    disjoint_left.mpr fun i hi inside => (mem_sdiff.mp hi).2
      (mem_union_left _ (mem_union_right _ inside))
  apply good
  refine lose_transfer ps D z free (fun _ _ => rfl)
    (fun _ h out => (out (mem_sdiff.mp h).1).elim) ?_ loss
  rintro f frozen ⟨q, hq, bad⟩
  by_cases same : q = c
  · subst q
    refine ⟨e, mem_erase.mpr ⟨ne, he⟩, ?_⟩
    intro holds
    obtain ⟨l, hl, trueAt⟩ := List.any_eq_true.mp holds
    have eq : put f D z l.1 = l.2 := beq_iff_eq.mp trueAt
    have wrong : z l.1 ≠ l.2 := fun hit => dead (List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr hit⟩)
    by_cases inside : l.1 ∈ D
    · exact wrong (by simpa [put, inside] using eq)
    rw [put, ite_eq_right inside] at eq
    by_cases future : l.1 ∈ p.2 ∪ scope ps
    · have kept : l.1 ∈ base p ps R := by
        rcases mem_union.mp future with lft|rgt
        · exact mem_union_left _ (mem_union_left _ lft)
        exact by_contra fun outside => inside (mem_sdiff.mpr ⟨rgt, outside⟩)
      have found : l ∈ front p ps c := by
        by_contra missing
        exact no l (mem_sdiff.mpr ⟨mem_product.mpr ⟨kept, mem_univ _⟩, missing⟩)
          (mem_filter.mpr ⟨List.mem_toFinset.mpr hl, future⟩)
      exact bad (List.any_eq_true.mpr
        ⟨l, List.mem_toFinset.mp (mem_filter.mp found).1, beq_iff_eq.mpr eq⟩)
    have old := agree l.1 future
    simp only [mem_union, not_or] at future
    have st := frozen _ future.2
    rw [step, put, ite_eq_right future.1] at st
    exact wrong (old.symm.trans (st.trans eq))
  refine ⟨q, mem_erase.mpr ⟨same, small hq⟩, ?_⟩
  intro holds
  obtain ⟨l, hl, trueAt⟩ := List.any_eq_true.mp holds
  have off : l.1 ∉ D := fun h =>
    (mem_sdiff.mp h).2 (mem_union_right _ (mem_vars hq hl))
  exact bad (List.any_eq_true.mpr ⟨l, hl, by simpa [put, off] using trueAt⟩)

end B0013
