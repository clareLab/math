module

public import B0192.CrossedProduct.DiagonalAction
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

variable {k G : Type*} [Field k] [Group G] (H : Subgroup G)
  {M V : Type*} [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]

noncomputable def diagonalAugmentation (V : Type*) [AddCommGroup V] [Module k V]
    [Module (MonoidAlgebra k H) V] [IsScalarTower k (MonoidAlgebra k H) V] :
    (diagonalRepresentation H k (MonoidAlgebra k G) V).asModule →ₗ[MonoidAlgebra k H] V := by
  let ε := (MonoidAlgebra.lift k k G 1).toLinearMap
  let e := (diagonalRepresentation H k (MonoidAlgebra k G) V).asModuleEquiv
  let l := (TensorProduct.lid k V).toLinearMap.comp ((ε.rTensor V).comp e.toLinearMap)
  refine equivariantOfLinearOfComm l ?_
  intro h y
  change l (of k H h • y) = of k H h • l y
  obtain ⟨t, rfl⟩ := e.symm.surjective y
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, smul_add, map_add, hs, ht, map_add, smul_add]
  | tmul m z =>
    have hl (x : MonoidAlgebra k G) (v : V) :
        l (diagonalTensor H k x v) = MonoidAlgebra.lift k k G 1 x • v := rfl
    change l (of k H h • diagonalTensor H k m z) =
      of k H h • l (diagonalTensor H k m z)
    rw [diagonalTensor_smul, hl, hl, smul_eq_mul, map_mul, lift_of,
      MonoidHom.one_apply, one_mul, smul_algebra_smul_comm]

theorem diagonalAugmentation_surjective :
    Function.Surjective (diagonalAugmentation (k := k) H V) := by
  intro z
  refine ⟨diagonalTensor H k (1 : MonoidAlgebra k G) z, ?_⟩
  change MonoidAlgebra.lift k k G 1 1 • z = z
  rw [map_one, one_smul]

variable (V) (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)

theorem diagonalMap_range (hδ : ∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0) :
    (diagonalMap H V δ).range = (diagonalAugmentation (k := k) H V).ker := by
  let ε := (MonoidAlgebra.lift k k G 1).toLinearMap
  have he : Function.Exact (δ.restrictScalars k) ε := fun x => (hδ x).symm
  have ht := Module.Flat.rTensor_exact V he
  ext x
  rw [LinearMap.mem_ker]
  change x ∈ Set.range ((δ.restrictScalars k).rTensor V) ↔
    TensorProduct.lid k V (ε.rTensor V x) = 0
  rw [map_eq_zero_iff _ (TensorProduct.lid k V).injective]
  exact (ht x).symm

noncomputable def cyclicMap {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    (m : W) : R →ₗ[R] W where
  toFun r := r • m
  map_add' r s := add_smul r s m
  map_smul' r s := mul_smul r s m

theorem diagonalMap_ker (m : M) (hδ : δ.ker = Submodule.span (MonoidAlgebra k G) {m}) :
    (diagonalMap H V δ).ker =
      (diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) m)).range := by
  let f := cyclicMap (R := MonoidAlgebra k G) m
  have he : Function.Exact (f.restrictScalars k) (δ.restrictScalars k) := by
    intro x
    change x ∈ δ.ker ↔ ∃ r : MonoidAlgebra k G, r • m = x
    rw [hδ, Submodule.mem_span_singleton]
  exact LinearMap.exact_iff.mp (show Function.Exact (diagonalMap H V f) (diagonalMap H V δ)
    from fun x => Module.Flat.rTensor_exact V he x)

end B0192
