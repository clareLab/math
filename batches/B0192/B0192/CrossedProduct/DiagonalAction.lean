module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.AlgebraTower

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

variable {k G : Type*} [Field k] [Group G] (H : Subgroup G)
  {M N V : Type*} [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup N] [Module k N] [Module (MonoidAlgebra k G) N]
  [IsScalarTower k (MonoidAlgebra k G) N]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]

noncomputable abbrev diagonalRepresentation (k : Type*) [Field k] (M V : Type*)
    [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M]
    [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
    [IsScalarTower k (MonoidAlgebra k H) V] : Representation k H (M ⊗[k] V) :=
  Representation.tprod ((Representation.ofModule' (k := k) (G := G) M).comp H.subtype)
    (Representation.ofModule' V)

noncomputable def diagonalTensor (k : Type*) [Field k] [Module k M]
    [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M]
    [Module k V] [Module (MonoidAlgebra k H) V] [IsScalarTower k (MonoidAlgebra k H) V] :
    M →ₗ[k] V →ₗ[k] (diagonalRepresentation H k M V).asModule :=
  (TensorProduct.mk k M V).compr₂ (diagonalRepresentation H k M V).asModuleEquiv.symm.toLinearMap

theorem diagonalTensor_smul (h : H) (m : M) (z : V) :
    of k H h • diagonalTensor H k m z =
      diagonalTensor H k (of k G h.val • m) (of k H h • z) := by
  apply (diagonalRepresentation H k M V).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  rw [Representation.tprod_apply]
  change TensorProduct.map _ _ (m ⊗ₜ[k] z) = _
  rw [TensorProduct.map_tmul]
  rfl

noncomputable def diagonalMap (V : Type*) [AddCommGroup V] [Module k V]
    [Module (MonoidAlgebra k H) V] [IsScalarTower k (MonoidAlgebra k H) V]
    (f : M →ₗ[MonoidAlgebra k G] N) :
    (diagonalRepresentation H k M V).asModule →ₗ[MonoidAlgebra k H]
      (diagonalRepresentation H k N V).asModule := by
  let a := (diagonalRepresentation H k M V).asModuleEquiv
  let b := (diagonalRepresentation H k N V).asModuleEquiv
  let l := b.symm.toLinearMap.comp (((f.restrictScalars k).rTensor V).comp a.toLinearMap)
  refine equivariantOfLinearOfComm l ?_
  intro h y
  change l (of k H h • y) = of k H h • l y
  obtain ⟨t, rfl⟩ := a.symm.surjective y
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, smul_add, map_add, hs, ht, map_add, smul_add]
  | tmul m z =>
    have hl (x : M) (v : V) :
        l (diagonalTensor H k x v) = diagonalTensor H k (f x) v := rfl
    change l (of k H h • diagonalTensor H k m z) = _
    rw [diagonalTensor_smul, hl, map_smul f]
    exact (diagonalTensor_smul (k := k) H h (f m) z).symm

theorem diagonalMap_apply (f : M →ₗ[MonoidAlgebra k G] N) (m : M) (z : V) :
    diagonalMap H V f (diagonalTensor H k m z) = diagonalTensor H k (f m) z := rfl

end B0192
