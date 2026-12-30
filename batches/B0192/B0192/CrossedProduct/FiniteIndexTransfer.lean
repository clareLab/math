module

public import B0192.CrossedProduct.FiniteExtension

public section

namespace B0192

open MonoidAlgebra

variable {G : Type*} [Group G]

theorem isLeftCoherent_groupAlgebra_of_finiteIndex {k : Type*} [Ring k]
    (H : Subgroup G) [H.FiniteIndex] (h : IsLeftCoherent (MonoidAlgebra k H)) :
    IsLeftCoherent (MonoidAlgebra k G) := by
  classical
  let R := MonoidAlgebra k H
  let S := MonoidAlgebra k G
  let φ : R →+* S := mapDomainRingHom k H.subtype
  let _ : Module R S := Module.compHom S φ
  have : IsScalarTower R S S := ⟨fun a b c => mul_assoc (φ a) b c⟩
  let t (i : G ⧸ H) := i.out⁻¹
  have ht (x : G) : ∃ (i : G ⧸ H) (g : H), g.val * t i = x := by
    let i : G ⧸ H := ↑x⁻¹
    have he : (↑x⁻¹ : G ⧸ H) = ↑i.out := (QuotientGroup.out_eq' i).symm
    have hx : x * i.out ∈ H := by simpa only [inv_inv] using QuotientGroup.eq.mp he
    exact ⟨i, ⟨_, hx⟩, mul_inv_cancel_right _ _⟩
  have hm (g : H) (a : k) : φ (single g a) = single g.val a :=
    mapDomain_single
  have : Module.Finite R S := by
    let b (i : G ⧸ H) : S := single (t i) 1
    refine ⟨Submodule.fg_def.mpr ⟨Set.range b, Set.finite_range _, eq_top_iff.mpr ?_⟩⟩
    intro x hx
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ h h' => exact add_mem h h'
    | single g a =>
      obtain ⟨i, z, rfl⟩ := ht g
      have hh : b i ∈ Submodule.span R (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
      have he := Submodule.smul_mem _ (single z a : R) hh
      change φ (single z a) * single (t i) 1 ∈ Submodule.span R (Set.range b) at he
      rwa [hm, single_mul_single, mul_one] at he
  let c (x : S) : R := comapDomain H.subtype H.subtype_injective x
  have hc (r : R) (x : S) : c (φ r * x) = r * c x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [c]
    | add a b ha hb =>
      rw [map_add, add_mul, add_mul, ← ha, ← hb]
      exact comapDomain_add _ _ _ _
    | single g a =>
      rw [hm]
      ext z
      change (single g.val a * x : MonoidAlgebra k G).coeff z.val =
        (single g a * c x : MonoidAlgebra k H).coeff z
      rw [coeff_single_mul_apply, coeff_single_mul_apply]
      rfl
  let p (i : G ⧸ H) : S →ₗ[R] R :=
    { toFun := fun x => c (x * single (t i)⁻¹ 1)
      map_add' := fun x y => by rw [add_mul]; exact comapDomain_add _ _ _ _
      map_smul' := fun r x => by
        change c (φ r * x * single (t i)⁻¹ 1) = r * c (x * single (t i)⁻¹ 1)
        rw [mul_assoc, hc] }
  apply isLeftCoherent_of_finite_extension h p
  intro x hx
  ext g
  obtain ⟨i, z, rfl⟩ := ht g
  have he := congrArg (fun y : R => y.coeff z) (hx i)
  change (x * single (t i)⁻¹ 1 : MonoidAlgebra k G).coeff z.val = 0 at he
  rw [coeff_mul_single_apply, inv_inv, mul_one] at he
  exact he

theorem isCoherent_groupAlgebra_of_finiteIndex_subgroup {k : Type*} [Field k]
    (H : Subgroup G) [H.FiniteIndex] (h : IsLeftCoherent (MonoidAlgebra k H)) :
    IsCoherent (MonoidAlgebra k G) :=
  isCoherent_groupAlgebra_of_left _ (isLeftCoherent_groupAlgebra_of_finiteIndex H h)

end B0192
