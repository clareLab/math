module

public import B0192.CrossedProduct.DiagonalAction

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

variable {k G : Type*} [Field k] [Group G] (H : Subgroup G)
  {M V : Type*} [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]
  {α ι : Type*} (x : α → M) (v : Module.Basis ι k V)

theorem exists_diagonal_basis (b : Module.Basis (H × α) k M)
    (hb : ∀ h a, b (h, a) = of k G h.val • x a) :
    ∃ B : Module.Basis (α × ι) (MonoidAlgebra k H)
        (diagonalRepresentation H k M V).asModule,
      ∀ a i, B (a, i) = diagonalTensor H k (x a) (v i) := by
  let F := (α × ι) →₀ MonoidAlgebra k H
  let w (j : α × ι) := diagonalTensor H k (x j.1) (v j.2)
  let L := Finsupp.linearCombination (MonoidAlgebra k H) w
  let e := (diagonalRepresentation H k M V).asModuleEquiv
  let u (a : α) : V →ₗ[k] F :=
    v.constr k fun i => Finsupp.single (a, i) (1 : MonoidAlgebra k H)
  have hu (a i) : u a (v i) = Finsupp.single (a, i) 1 := v.constr_basis _ _ i
  have hw (a i) : L (u a (v i)) = diagonalTensor H k (x a) (v i) := by
    rw [hu, Finsupp.linearCombination_single, one_smul]
  have hL (a z) : L (u a z) = diagonalTensor H k (x a) z := by
    have h : (L.restrictScalars k).comp (u a) = diagonalTensor H k (x a) :=
      v.ext fun i => hw a i
    exact DFunLike.congr_fun h z
  let ρ := Representation.ofModule' (k := k) (G := H) V
  let σ := Representation.ofModule' (k := k) (G := H) F
  let t (j : H × α) := (σ j.1).comp ((u j.2).comp (ρ j.1⁻¹))
  let T := (TensorProduct.lift (b.constr k t)).comp e.toLinearMap
  have ht (h : H) (a : α) (z : V) :
      T (diagonalTensor H k (of k G h.val • x a) z) =
        of k H h • u a (of k H h⁻¹ • z) := by
    rw [← hb]
    change TensorProduct.lift (b.constr k t) (b (h, a) ⊗ₜ[k] z) = _
    rw [TensorProduct.lift.tmul, Module.Basis.constr_basis]
    rfl
  have hl : T.comp (L.restrictScalars k) = LinearMap.id := by
    apply ((MonoidAlgebra.basis H k).smulTower
      (Finsupp.basisSingleOne (ι := α × ι) (R := MonoidAlgebra k H))).ext
    rintro ⟨h, a, i⟩
    rw [Module.Basis.smulTower_apply, Finsupp.coe_basisSingleOne]
    change T (L (of k H h • Finsupp.single (a, i) 1)) =
      of k H h • Finsupp.single (a, i) 1
    rw [← hu, map_smul, hw, diagonalTensor_smul, ht, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]
  have hr : (L.restrictScalars k).comp T = LinearMap.id := by
    apply ((b.tensorProduct v).map e.symm).ext
    rintro ⟨⟨h, a⟩, i⟩
    rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply, hb]
    change L (T (diagonalTensor H k (of k G h.val • x a) (v i))) =
      diagonalTensor H k (of k G h.val • x a) (v i)
    rw [ht, map_smul, hL, diagonalTensor_smul, ← mul_smul, ← map_mul,
      mul_inv_cancel, map_one, one_smul]
  have h : Function.Bijective L :=
    ⟨Function.LeftInverse.injective (g := T) (fun y => DFunLike.congr_fun hl y),
      Function.RightInverse.surjective (g := T) (fun y => DFunLike.congr_fun hr y)⟩
  refine ⟨Finsupp.basisSingleOne.map (LinearEquiv.ofBijective L h), fun a i => ?_⟩
  rw [Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  change L (Finsupp.single (a, i) 1) = _
  rw [← hu, hw]

end B0192
