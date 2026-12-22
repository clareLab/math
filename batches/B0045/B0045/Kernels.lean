module

public import B0045.Profile
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.Lattice.Union

@[expose] public section

namespace B0045

open Statements Finset

variable {M I : Type} [AddCommGroup M] [Fintype I] [DecidableEq I] {k : ℕ} {a l : I}

omit [DecidableEq I] in
theorem totalSum_apply (y : I → M) : totalSum y = ∑ j, y j := by
  simp [totalSum]

theorem mem_coordinate {i : I} {y : I → M} :
    y ∈ kernelFamily k a l (Sum.inl i) ↔ y i = 0 := by
  change y ∈ (Pi.evalAddMonoidHom (fun _ => M) i).ker ↔ _
  simp

theorem mem_omitted {i : I} {y : I → M} :
    y ∈ kernelFamily k a l (Sum.inr (Sum.inl i)) ↔ ∑ j ∈ univ.erase i, y j = 0 := by
  change y ∈ (omittedSum i).ker ↔ _
  rw [AddMonoidHom.mem_ker]
  simp [omittedSum]

theorem mem_total {y : I → M} :
    y ∈ kernelFamily k a l (Sum.inr (Sum.inr 0)) ↔ ∑ j, y j = 0 := by
  change y ∈ totalSum.ker ↔ _
  rw [AddMonoidHom.mem_ker, totalSum_apply]

theorem mem_difference {y : I → M} :
    y ∈ kernelFamily k a l (Sum.inr (Sum.inr 1)) ↔ (∀ i, i ≠ l → y i = y a) ∧ k • y l = 0 := by
  change y ∈ (differenceMap k a l).ker ↔ _
  rw [AddMonoidHom.mem_ker, Prod.ext_iff, funext_iff]
  refine and_congr (forall_congr' fun i => ?_) (by simp [differenceMap])
  by_cases h : i = l <;> simp [differenceMap, h, sub_eq_zero]

theorem mem_coordinates_erase {i : I} {y : I → M} :
    y ∈ ((univ.erase i).sup fun j => ({Sum.inl j} : Finset (I ⊕ I ⊕ Fin 2))).inf
        (kernelFamily k a l) ↔ ∀ j, j ≠ i → y j = 0 := by
  rw [Finset.sup_eq_biUnion, Finset.inf_biUnion, Finset.inf_eq_iInf]
  simp [AddSubgroup.mem_iInf, mem_coordinate]

theorem mem_omitted_all {y : I → M} :
    y ∈ (univ.sup fun j => ({Sum.inr (Sum.inl j)} : Finset (I ⊕ I ⊕ Fin 2))).inf
        (kernelFamily k a l) ↔ ∀ i, ∑ j ∈ univ.erase i, y j = 0 := by
  rw [Finset.sup_eq_biUnion, Finset.inf_biUnion, Finset.inf_eq_iInf]
  simp [AddSubgroup.mem_iInf, mem_omitted]

theorem sum_eq_nsmul_add (hc : Fintype.card I = k + 1) {y : I → M}
    (hd : ∀ i, i ≠ l → y i = y a) : ∑ j, y j = k • y a + y l := by
  rw [← Finset.sum_erase_add univ y (mem_univ l)]
  congr 1
  rw [Finset.sum_congr rfl fun j hj => hd j (Finset.ne_of_mem_erase hj), Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ l), Finset.card_univ, hc, Nat.add_sub_cancel]

theorem omitted_eq_zero (hc : Fintype.card I = k + 1) {y : I → M}
    (hd : ∀ i, ∑ j ∈ univ.erase i, y j = 0) : (∀ i, y i = ∑ j, y j) ∧ k • ∑ j, y j = 0 := by
  have hy : ∀ i, y i = ∑ j, y j := fun i => by
    rw [← Finset.sum_erase_add univ y (mem_univ i), hd i, zero_add]
  refine ⟨hy, ?_⟩
  have h := Finset.sum_congr rfl fun i (_ : i ∈ univ) => hy i
  rw [Finset.sum_const, Finset.card_univ, hc, succ_nsmul] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

end B0045
