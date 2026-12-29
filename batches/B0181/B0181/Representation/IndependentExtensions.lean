module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace B0181

open Algebra

theorem exists_algebraicallyClosed_extension (H ι : Type) [Field H] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra H Ω)
      (y : ι → Ω), AlgebraicIndependent H y := by
  let F := FractionRing (MvPolynomial ι H)
  let Ω := AlgebraicClosure F
  have ht := (MvPolynomial.algebraicIndependent_X ι H).map'
    (f := IsScalarTower.toAlgHom H (MvPolynomial ι H) F) (IsFractionRing.injective _ _)
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, _,
    ht.map' (f := IsScalarTower.toAlgHom H F Ω) (algebraMap F Ω).injective⟩

theorem exists_independent_extensions (K H L : Type) [Field K] [Field H] [Field L]
    [Algebra K H] [Algebra K L] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra H Ω) (_ : Algebra L Ω)
      (_ : IsScalarTower K H Ω) (_ : IsScalarTower K L Ω),
      ∀ (ι : Type) (x : ι → H),
        AlgebraicIndependent K x ↔ AlgebraicIndependent L (algebraMap H Ω ∘ x) := by
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' K L
  obtain ⟨Ω, _, _, _, y, hy⟩ := exists_algebraicallyClosed_extension H ι
  let : Algebra K Ω := ((algebraMap H Ω).comp (algebraMap K H)).toAlgebra
  have : IsScalarTower K H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hyK := hy.restrictScalars (algebraMap K H).injective
  let R := Algebra.adjoin K (Set.range t)
  let T := Algebra.adjoin K (Set.range y)
  let e : R ≃ₐ[K] T := ht.1.aevalEquiv.symm.trans hyK.aevalEquiv
  let : Algebra R T := e.toAlgHom.toAlgebra
  let f : R →ₐ[K] Ω := T.val.comp e.toAlgHom
  let : Algebra R Ω := f.toAlgebra
  have : IsScalarTower R T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.IsTorsionFree R Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (Subtype.val_injective.comp e.injective)
  have : Algebra.IsAlgebraic R L := ht.1.isTranscendenceBasis_iff_isAlgebraic.mp ht
  let g : L →ₐ[R] Ω := IsAlgClosed.lift
  let : Algebra L Ω := g.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := R) (S := L) (A := Ω)
    fun z => (g.commutes z).symm
  have : IsScalarTower K L Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    calc algebraMap K Ω z = f (algebraMap K R z) := (f.commutes z).symm
      _ = g (algebraMap R L (algebraMap K R z)) := (g.commutes _).symm
      _ = algebraMap L Ω (algebraMap K L z) := by rw [← IsScalarTower.algebraMap_apply]; rfl
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun I x => ?_⟩
  constructor
  · intro hx
    have H₁ := hx.sumElim_comp hy
    have H₂ : AlgebraicIndependent K (Sum.elim (algebraMap H Ω ∘ x) y) := by
      convert H₁.comp (Equiv.sumComm I ι) (Equiv.sumComm I ι).injective using 1
      ext (i | j) <;> rfl
    have H₃ : AlgebraicIndependent T (algebraMap H Ω ∘ x) :=
      (AlgebraicIndependent.sumElim_iff.mp H₂).2
    have H₄ : AlgebraicIndependent R (algebraMap H Ω ∘ x) :=
      H₃.restrictScalars (show Function.Injective (algebraMap R T) from e.injective)
    exact H₄.extendScalars L
  · intro hx
    have H₁ := hx.restrictScalars (algebraMap K L).injective
    exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K H Ω) H₁

end B0181
