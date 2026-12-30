module

public import B0192.CrossedProduct.Coherence
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192

variable {G : Type*} [Group G]

theorem isCoherent_groupAlgebra_of_finiteIndex (k : Type*) [Field k]
    (H : Subgroup G) [H.FiniteIndex] [IsMulFG H] (hc : ∀ a b : H, a * b = b * a) :
    IsCoherent (MonoidAlgebra k G) := by
  classical
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  let _ := Fintype.ofFinite (G ⧸ H)
  let t (a : G ⧸ H) := a.out⁻¹
  apply isCoherent_groupAlgebra_of_finite_cosets k H.subtype (Finset.univ.image t)
  intro x
  let a : G ⧸ H := ↑x⁻¹
  have he : (↑x⁻¹ : G ⧸ H) = ↑a.out := (QuotientGroup.out_eq' a).symm
  have hh : x * a.out ∈ H := by simpa only [inv_inv] using QuotientGroup.eq.mp he
  exact ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ⟨_, hh⟩,
    mul_inv_cancel_right _ _⟩

theorem isCoherent_groupAlgebra_of_isCyclic (k : Type*) [Field k] [IsCyclic G] :
    IsCoherent (MonoidAlgebra k G) := by
  obtain ⟨a, ha⟩ := exists_zpow_surjective G
  let f := zpowersHom G a
  refine isCoherent_groupAlgebra_of_finite_cosets k f {1} (fun x => ?_)
  obtain ⟨n, hn⟩ := ha x
  exact ⟨1, Finset.mem_singleton_self _, Multiplicative.ofAdd n, (mul_one _).trans hn⟩

theorem oneRelatorCoherence_of_subsingleton (ι k : Type*) [Subsingleton ι] [Field k]
    (r : FreeGroup ι) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {r})) := by
  classical
  let N := Subgroup.normalClosure {r}
  let q := QuotientGroup.mk' N
  let a : FreeGroup ι := if h : Nonempty ι then FreeGroup.of h.some else 1
  have ha (x : FreeGroup ι) : x ∈ Subgroup.zpowers a := by
    induction x with
    | one => exact Subgroup.one_mem _
    | of b =>
      have he : a = FreeGroup.of b := by
        unfold a
        rw [dite_eq_left (show Nonempty ι from ⟨b⟩)]
        exact congrArg FreeGroup.of (Subsingleton.elim _ _)
      rw [he]
      exact Subgroup.mem_zpowers _
    | inv_of _ ih => exact Subgroup.inv_mem _ ih
    | mul _ _ h h' => exact Subgroup.mul_mem _ h h'
  have : IsCyclic (FreeGroup ι ⧸ N) := by
    refine ⟨q a, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha y)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, (map_zpow q a n).symm⟩
  exact isCoherent_groupAlgebra_of_isCyclic k

end B0192
