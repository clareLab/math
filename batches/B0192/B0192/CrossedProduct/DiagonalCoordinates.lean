module

public import B0192.CrossedProduct.DiagonalRestriction

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {G k : Type u} [Group G] [Field k] (H : Subgroup G)
  {V ι : Type*} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]
  (v : Module.Basis ι k V)
  (B : Module.Basis ((G ⧸ H) × ι) (MonoidAlgebra k H)
    (diagonalRepresentation H k (MonoidAlgebra k G) V).asModule)
  (hB : ∀ a i, B (a, i) = diagonalTensor H k (of k G (rightRepresentative H a)) (v i))
  (E : DivRep ((groupAlgebra k H).sub ⊤))

noncomputable def scalarCoordinates {R D M α : Type*} [Semiring R] [Semiring D]
    [AddCommMonoid M] [Module R M] (b : Module.Basis α R M) (f : R →+* D) :
    M →ₛₗ[f] (α →₀ D) where
  toFun x := (b.repr x).mapRange f (map_zero f)
  map_add' x y := by rw [map_add, Finsupp.mapRange_add (map_add f)]
  map_smul' r x := by
    ext i
    simp [map_smul, smul_eq_mul]

noncomputable abbrev groupAlgebraMap : MonoidAlgebra k H →+* E.D :=
  (groupAlgebra k H).totalMap E

include hB

theorem scalarCoordinates_diagonalTensor (x : G ⧸ H) (z : V) :
    let X := groupAlgebra k H
    let f := (X.totalMap E).comp X.coeff
    scalarCoordinates B (groupAlgebraMap H E)
        (diagonalTensor H k (of k G (rightRepresentative H x)) z) =
      ((v.repr z).embDomain (fiberInclusion x)).mapRange f (map_zero f) := by
  intro X f
  let l := scalarCoordinates B (groupAlgebraMap H E)
  obtain ⟨y, rfl⟩ := v.repr.symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [map_add, map_add, map_add, hy, hz, Finsupp.embDomain_add,
      Finsupp.mapRange_add (map_add f)]
  | single i c =>
    rw [Module.Basis.repr_symm_single, map_smul, ← hB, ← IsScalarTower.algebraMap_smul
      (MonoidAlgebra k H), map_smulₛₗ, Finsupp.embDomain_single, Finsupp.mapRange_single]
    have he : l (B (x, i)) = Finsupp.single (x, i) 1 := by
      change (B.repr (B (x, i))).mapRange (groupAlgebraMap H E) (map_zero _) = _
      rw [Module.Basis.repr_self, Finsupp.mapRange_single, map_one]
    rw [he, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem scalarCoordinates_translate (g : G) (a : k) (j : (G ⧸ H) × ι) :
    scalarCoordinates B (groupAlgebraMap H E)
      (diagonalTensor H k (of k G (rightRepresentative H j.1 * g)) (a • v j.2)) =
    inducedTranslation H E (Representation.ofModule' V) v g a j := by
  let d := schreierGenerator H g j.1
  let y := rightTranslate H g j.1
  have ht : diagonalTensor H k (of k G (rightRepresentative H j.1 * g)) (a • v j.2) =
      of k H d • diagonalTensor H k (of k G (rightRepresentative H y))
        (a • of k H d⁻¹ • v j.2) := by
    rw [diagonalTensor_smul, smul_eq_mul, ← map_mul, schreierGenerator_mul,
      smul_algebra_smul_comm, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  rw [ht, map_smulₛₗ, scalarCoordinates_diagonalTensor H v B hB E]
  rfl

end B0192
