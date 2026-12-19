module

public import B0023.Points
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace B0023
open Finset Statements

variable {I X : Type} [Fintype X] [DecidableEq X]

def Possible (s : Sample I X) := ∀ i, ∃ x, x ∉ s i

structure Protects (keep : Sample I X → Sample I X) (answer : Sample I X → I → X) : Prop where
  subset : ∀ s, Possible s → ∀ i, keep s i ⊆ s i
  correct : ∀ s, Possible s → ∀ i, answer s i ∉ s i
  stays : ∀ s t, Possible s → (∀ i, keep s i ⊆ t i) → (∀ i, t i ⊆ s i) → answer s = answer t

structure Scheme (I X : Type) [Fintype I] (k : ℕ) where
  keep : Sample I X → Sample I X
  answer : Sample I X → I → X
  safe : Protects keep answer
  bound : ∀ s, Possible s → ∑ i, (keep s i).card ≤ k

def except (p : I → X) : Sample I X := fun i => univ.erase (p i)

theorem possible (p : I → X) : Possible (except p) :=
  fun i => ⟨p i, notMem_erase _ _⟩

variable {keep : Sample I X → Sample I X} {answer : Sample I X → I → X}

theorem Protects.forced (h : Protects keep answer) (p : I → X) : answer (except p) = p := by
  funext i
  exact by_contradiction fun e => h.correct _ (possible p) i (mem_erase.mpr ⟨e, mem_univ _⟩)

theorem Protects.no_clash (h : Protects keep answer) {p q : I → X} (ne : p ≠ q) :
    (∃ i, q i ∈ keep (except p) i) ∨ (∃ i, p i ∈ keep (except q) i) := by
  by_contra! no
  let common : Sample I X := fun i => except p i ∩ except q i
  have a : answer (except p) = answer common :=
    h.stays _ _ (possible p) (fun i => subset_inter (h.subset _ (possible p) i)
      (fun x hx => mem_erase.mpr ⟨fun e => no.1 i (e ▸ hx), mem_univ _⟩))
      (fun _ => inter_subset_left)
  have b : answer (except q) = answer common :=
    h.stays _ _ (possible q) (fun i => subset_inter
      (fun x hx => mem_erase.mpr ⟨fun e => no.2 i (e ▸ hx), mem_univ _⟩)
      (h.subset _ (possible q) i)) (fun _ => inter_subset_right)
  exact ne ((h.forced p).symm.trans (a.trans (b.symm.trans (h.forced q))))

variable [DecidableEq I]

private def flip (i : I) (z : (I → X) × X) : (I → X) × X :=
  (Function.update z.1 i z.2, z.1 i)

omit [Fintype X] [DecidableEq X] in
private theorem again (i : I) : Function.Involutive (flip (X := X) i) := by
  rintro ⟨p, x⟩
  simp [flip, Function.update_idem]

private theorem Protects.charge (h : Protects keep answer) (p : I → X) (i : I) (x : X)
    (diff : x ≠ p i) :
    x ∈ keep (except p) i ∨ p i ∈ keep (except (Function.update p i x)) i := by
  let q := Function.update p i x
  have at_i : q i = x := Function.update_self ..
  have off (j : I) (ne : j ≠ i) : q j = p j := Function.update_of_ne ne ..
  have ne : p ≠ q := fun eq => diff (at_i.symm.trans (congrFun eq.symm i))
  rcases h.no_clash ne with ⟨j, hj⟩ | ⟨j, hj⟩
  · have j_eq : j = i := by
      by_contra e
      exact (mem_erase.mp (h.subset _ (possible p) j hj)).1 (off j e)
    subst j
    exact .inl (at_i ▸ hj)
  · have j_eq : j = i := by
      by_contra e
      exact (mem_erase.mp (h.subset _ (possible q) j hj)).1 (off j e).symm
    subst j
    exact .inr hj

variable [Fintype I]

private theorem Protects.row (h : Protects keep answer) (i : I) :
    Fintype.card (I → X) * (Fintype.card X - 1) ≤
      2 * ∑ p : I → X, (keep (except p) i).card := by
  let edge (z : (I → X) × X) : ℕ := if z.2 ≠ z.1 i then 1 else 0
  let cost (z : (I → X) × X) : ℕ := if z.2 ∈ keep (except z.1) i then 1 else 0
  have le : ∑ z, edge z ≤ ∑ z, (cost z + cost (flip i z)) := by
    refine sum_le_sum ?_
    rintro ⟨p, x⟩ _
    by_cases ne : x ≠ p i
    · rcases h.charge p i x ne with a | b
      · simp [cost, edge, a, ne]
      simp [cost, edge, flip, b, ne]
    simp [edge, not_not.mp ne]
  have equal : (∑ z, cost (flip i z)) = ∑ z, cost z :=
    Fintype.sum_equiv ⟨flip i, flip i, again i, again i⟩ _ _ (fun _ => rfl)
  rw [sum_add_distrib, equal, ← two_mul, Fintype.sum_prod_type, Fintype.sum_prod_type cost] at le
  simp only [edge, cost, sum_boole, filter_ne', filter_mem_eq_inter] at le
  simpa [card_erase_of_mem] using le

theorem Protects.lower [Nonempty X] (h : Protects keep answer) {k : ℕ}
    (cap : ∀ s, Possible s → ∑ i, (keep s i).card ≤ k) :
    Fintype.card I * (Fintype.card X - 1) ≤ 2*k := by
  have bound : ∑ p : I → X, ∑ i, (keep (except p) i).card ≤ Fintype.card (I → X) * k := by
    simpa using sum_le_sum (s := (univ : Finset (I → X))) (fun p _ => cap _ (possible p))
  have all := sum_le_sum (s := (univ : Finset I)) (fun i _ => h.row i)
  rw [← mul_sum, ← mul_sum, sum_comm] at all
  have le := all.trans (Nat.mul_le_mul_left 2 bound)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → X))
  simpa [mul_assoc, mul_left_comm, mul_comm] using le

end B0023
