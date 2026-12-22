module

public import B0012.Game
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

@[expose] public section

namespace B0012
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

def CoreBound (ps : List Block) (d s : ℕ) : Prop :=
  ∀ (K : ClauseSet) (a : Assignment), (∀ c ∈ K, c.length ≤ d) → Lose K ps a →
    ∃ R ⊆ K, R.card ≤ s ∧ Lose R ps a

def front (p : Block) (ps : List Block) (c : Clause) :=
  c.toFinset.filter fun l => l.1 ∈ p.2 ∪ scope ps

def base (p : Block) (ps : List Block) (R : ClauseSet) :=
  (p.2 ∪ exist ps) ∪ vars R

def blockers (p : Block) (ps : List Block) (R : ClauseSet) (c : Clause) :=
  ((base p ps R) ×ˢ (univ : Finset Bool)) \ front p ps c

theorem vars_bound (h : ∀ c ∈ K, c.length ≤ d) : (vars K).card ≤ d * K.card := by
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro c hc
  exact (List.toFinset_card_le _).trans (by rw [List.length_map];exact h c hc)

theorem card_blockers_le {p : Block} {R : ClauseSet} {n : ℕ}
    (width : ∀ e ∈ R, e.length ≤ d) (little : R.card ≤ n) :
    (blockers p ps R c).card ≤ 2 * ((exist (p :: ps)).card + d * n) := by
  apply (card_le_card sdiff_subset).trans
  rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((vars_bound width).trans (Nat.mul_le_mul_left _ little)) _)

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

theorem extend_core {p : Block} {n : ℕ} (prev : CoreBound ps d n) :
    CoreBound (p :: ps) d ((2 * ((exist (p :: ps)).card + d * n) + 1) ^ d) := by
  classical
  intro F a width lose
  let fam := F.powerset.filter fun K => Lose K (p :: ps) a
  obtain ⟨K, hK, mini⟩ := exists_min_image fam Finset.card ⟨F, by simp [fam, lose]⟩
  obtain ⟨sub, loss⟩ := mem_filter.mp hK
  have subK := mem_powerset.mp sub
  refine ⟨K, subK, ?_, loss⟩
  obtain ⟨y, hy⟩ := loss
  have localWidth : ∀ c ∈ K, c.length ≤ d := fun c h => width c (subK h)
  have pick (c) (hc : c ∈ K) :
      ∃ x, ¬ Lose (K.erase c) ps (step a p y x) := by
    by_contra! all
    have smaller : K.erase c ∈ fam := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans subK), ⟨y, all⟩⟩
    exact (not_le_of_gt (card_lt_card (erase_ssubset hc))) (mini _ smaller)
  choose! x wins using pick
  have hfalse (e) (he : e ∈ K) :
      ∃ z, ¬ Holds e z ∧ AgreeOff (· ∈ p.2 ∪ scope ps) (put a p.1 y) z := by
    obtain ⟨z, eq, miss⟩ := witness (hy (x e)) (wins e he)
    refine ⟨z, miss, fun i hi => ?_⟩
    simp only [mem_union, not_or] at hi
    simpa only [step, put, hi.1, ↓reduceIte] using eq i hi.2
  choose R subR tiny bad using (fun c => prev K _ localWidth (hy (x c)))
  apply card_le_pow_of_cross K (front p ps) (fun c => blockers p ps (R c) c)
  · intro c hc
    exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (localWidth c hc))
  · exact fun c _ => card_blockers_le (fun e he => localWidth e (subR c he)) (tiny c)
  · exact fun c _ => disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 l
  exact fun c hc => exists_blocker (subR c) (bad c) (wins c hc) hfalse

theorem small_core (ps : List Block) (d k : ℕ) (cap : (exist ps).card ≤ k) :
    CoreBound ps d (bound k d ps.length) := by
  induction ps with
  | nil =>
    intro K a _ loss
    obtain ⟨c, hc, bad⟩ := loss
    exact ⟨{c}, singleton_subset_iff.mpr hc, by simp [bound], c, mem_singleton_self _, bad⟩
  | cons p ps ih =>
    have next : (exist ps).card ≤ k := (card_le_card
      (show exist ps ⊆ exist (p :: ps) from subset_union_right)).trans cap
    intro K a width loss
    obtain ⟨R, sub, tiny, bad⟩ := extend_core (p := p) (ih next) K a width loss
    refine ⟨R, sub, tiny.trans ?_, bad⟩
    rw [List.length_cons, bound]
    exact Nat.pow_le_pow_left (by omega) _

theorem wins_on_subcube {k : ℕ} {p : Block} {y : Assignment}
    (width : ∀ c ∈ K, c.length ≤ d) (cap : (exist (p :: ps)).card ≤ k)
    (bad : ∀ x, Lose K ps (step a p y x)) :
    ∃ I ⊆ p.1, I.card ≤ d * bound k d (ps.length + 1) ∧
      ∀ y' : Assignment, (∀ i ∈ I, y' i = y i) → ∀ x, Lose K ps (step a p y' x) := by
  let q : Block := (∅, p.2)
  have st (z x) : step (put a p.1 y) q z x = step a p y x := by
    funext i; simp [q, step, put]
  have failure : Lose K (q :: ps) (put a p.1 y) :=
    ⟨a, fun x => by rw [st]; exact bad x⟩
  obtain ⟨R, sub, tiny, loss⟩ := small_core (q :: ps) d k cap _ _ width failure
  refine ⟨vars R ∩ p.1, inter_subset_right, (card_le_card inter_subset_left).trans
    ((vars_bound (fun c h => width c (sub h))).trans (Nat.mul_le_mul_left _ tiny)), ?_⟩
  obtain ⟨z, go⟩ := loss
  intro y' same x
  have old := go x
  rw [st] at old
  apply copy_loss sub _ old
  intro i hi
  by_cases inside : i ∈ p.1
  · simp [step, put, inside, same i (mem_inter.mpr ⟨hi, inside⟩)]
  simp [step, put, inside]

theorem small_cores : SmallCores :=
  ⟨fun _ ps d k _ width cap loss => small_core ps d k cap _ _ width loss,
    fun _ _ _ _ _ _ _ width cap bad => wins_on_subcube width cap bad⟩

end B0012
