module

public import B0192.CrossedProduct.FreeSubgroupCoherence
public import Mathlib.Algebra.MonoidAlgebra.Opposite
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

public section

namespace B0192

theorem fg_ker_of_isLeftCoherent {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : IsLeftCoherent R) (f : M →ₗ[R] R) : f.ker.FG := by
  have : Module.FinitePresentation R f.range := h _ (Submodule.fg_range f)
  have he : f.ker = f.rangeRestrict.ker := by
    ext x
    simp [LinearMap.mem_ker]
  rw [he]
  exact Module.FinitePresentation.fg_ker _ (LinearMap.range_eq_top.mp f.range_rangeRestrict)

theorem isLeftCoherent_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (h : IsLeftCoherent R) : IsLeftCoherent S := by
  intro I hI
  have : Module.Finite S I := Module.Finite.of_fg hI
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S I
  apply Module.finitePresentation_of_free_of_surjective f hf
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let g : (Fin n → R) →ₛₗ[e.toRingHom] (Fin n → S) :=
    { toFun := fun x i => e (x i)
      map_add' := fun x y => funext fun i => map_add e _ _
      map_smul' := fun r x => funext fun i => map_mul e _ _ }
  let q : (Fin n → R) →ₗ[R] R :=
    { toFun := fun x => e.symm (f (g x)).val
      map_add' := fun x y => by rw [map_add g, map_add f, Submodule.coe_add, map_add]
      map_smul' := fun r x => by
        rw [map_smulₛₗ, map_smul, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul]
        exact congrArg (· * _) (e.symm_apply_apply r) }
  have hk (x) : x ∈ q.ker ↔ g x ∈ f.ker := by
    change e.symm (f (g x)).val = 0 ↔ f (g x) = 0
    rw [map_eq_zero_iff _ e.symm.injective]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  have he : q.ker.map g = f.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hk _).mp hx
    · intro hy
      let x (i : Fin n) := e.symm (y i)
      have hxy : g x = y := funext fun i => e.apply_symm_apply _
      exact ⟨x, (hk x).mpr (by rwa [hxy]), hxy⟩
  rw [← he]
  exact (fg_ker_of_isLeftCoherent h q).map g

variable {G : Type*} [Group G]

theorem isCoherent_groupAlgebra_of_left (k : Type*) [Field k]
    (h : IsLeftCoherent (MonoidAlgebra k G)) : IsCoherent (MonoidAlgebra k G) := by
  let e : G ≃* Gᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op g⁻¹
      invFun := fun g => g.unop⁻¹
      left_inv := fun _ => inv_inv _
      right_inv := fun _ => by simp
      map_mul' := fun x y => by simp }
  let c : k ≃+* kᵐᵒᵖ :=
    { MulOpposite.opEquiv with
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => by simp [mul_comm] }
  let f := (MonoidAlgebra.mapRingEquiv G c).trans (MonoidAlgebra.mapDomainRingEquiv _ e)
  exact ⟨h, isLeftCoherent_of_ringEquiv (f.trans MonoidAlgebra.opRingEquiv.symm) h⟩

theorem isCoherent_groupAlgebra_of_free_subgroup (k : Type*) [Field k]
    (H : Subgroup G) [H.FiniteIndex] [IsFreeGroup H] : IsCoherent (MonoidAlgebra k G) :=
  isCoherent_groupAlgebra_of_left _ (isLeftCoherent_groupAlgebra_of_free_subgroup _ H)

theorem isCoherent_groupAlgebra_of_free (k : Type*) [Field k] [IsFreeGroup G] :
    IsCoherent (MonoidAlgebra k G) :=
  isCoherent_groupAlgebra_of_free_subgroup k (⊤ : Subgroup G)

theorem isCoherent_groupAlgebra_of_free_kernel {Q : Type*} [Group Q] [Finite Q]
    (k : Type*) [Field k] (q : G →* Q) {ι : Type*}
    (j : q.ker →* FreeGroup ι) (hj : Function.Injective j) : IsCoherent (MonoidAlgebra k G) := by
  have : IsFreeGroup q.ker := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm
  exact isCoherent_groupAlgebra_of_free_subgroup k q.ker

end B0192
