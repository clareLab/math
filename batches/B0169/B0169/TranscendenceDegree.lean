module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.AlgebraicClosure
public import B0169.IntegralKrullDimension
public import B0169.JacobianHeight

@[expose] public section

namespace B0169

open MvPolynomial Module

universe u

variable {F : Type u} {Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]

theorem exists_ringKrullDim_eq_trdeg_eq (R : Type u) [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R] :
    ∃ s : ℕ, ringKrullDim R = s ∧ Algebra.trdeg F R = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg F R
  let _ : Algebra (MvPolynomial (Fin s) F) R := g.toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial (Fin s) F) R :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) F) R := ⟨fun x => hint x⟩
  have hinj' : Function.Injective (algebraMap (MvPolynomial (Fin s) F) R) := hinj
  have : FaithfulSMul (MvPolynomial (Fin s) F) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj'
  refine ⟨s, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_isIntegral_of_injective hinj',
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [← trdeg_add_eq F (MvPolynomial (Fin s) F) (A := R),
      trdeg_eq_zero (R := MvPolynomial (Fin s) F) (A := R), add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]

theorem exists_ringKrullDim_quotient_ker_eq {σ : Type*} [Finite σ] (ξ : σ → Ω) :
    ∃ s : ℕ, ringKrullDim (MvPolynomial σ F ⧸ RingHom.ker (aeval (R := F) ξ)) = s ∧
      Algebra.trdeg F (Algebra.adjoin F (Set.range ξ)) = s := by
  have : Algebra.FiniteType F (Algebra.adjoin F (Set.range ξ)) :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨(Set.finite_range ξ).toFinset, by simp⟩
  obtain ⟨s, hdim, htr⟩ := exists_ringKrullDim_eq_trdeg_eq (F := F) (Algebra.adjoin F (Set.range ξ))
  refine ⟨s, ?_, htr⟩
  rw [ringKrullDim_eq_of_ringEquiv
    (RingEquivClass.toRingEquiv (Ideal.quotientKerEquivRange (aeval (R := F) ξ))),
    ← Algebra.adjoin_range_eq_range_aeval, hdim]

theorem trdeg_add_card_le {σ : Type*} [Fintype σ] (ξ : σ → Ω) {r : ℕ}
    (g : Fin r → MvPolynomial σ F) (hg : ∀ k, aeval ξ (g k) = 0)
    (hind : LinearIndependent Ω fun k i => aeval ξ (pderiv i (g k))) :
    ∃ s : ℕ, Algebra.trdeg F (Algebra.adjoin F (Set.range ξ)) = s ∧ s + r ≤ Fintype.card σ := by
  obtain ⟨s, hdim, htr⟩ := exists_ringKrullDim_quotient_ker_eq (F := F) ξ
  refine ⟨s, htr, ?_⟩
  have h := card_add_ringKrullDim_quotient_ker_le (aeval (R := F) ξ).toRingHom g hg hind
  have hk : RingHom.ker (aeval (R := F) ξ).toRingHom = RingHom.ker (aeval (R := F) ξ) := rfl
  rw [hk, hdim] at h
  have h' : ((r + s : ℕ) : WithBot ℕ∞) ≤ (Fintype.card σ : ℕ) := by exact_mod_cast h
  have h'' : r + s ≤ Fintype.card σ := by exact_mod_cast h'
  omega

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_intermediateField_adjoin (S : Set Ω) :
    Algebra.trdeg F (IntermediateField.adjoin F S) = Algebra.trdeg F (Algebra.adjoin F S) := by
  rw [← trdeg_add_eq F (Algebra.adjoin F S) (A := IntermediateField.adjoin F S),
    trdeg_eq_zero (R := Algebra.adjoin F S) (A := IntermediateField.adjoin F S), add_zero]

theorem trdeg_algebraicClosure_adjoin (S : Set Ω) :
    Algebra.trdeg F (algebraicClosure (IntermediateField.adjoin F S) Ω) =
      Algebra.trdeg F (Algebra.adjoin F S) := by
  rw [← trdeg_intermediateField_adjoin, ← trdeg_add_eq F (IntermediateField.adjoin F S)
    (A := algebraicClosure (IntermediateField.adjoin F S) Ω),
    trdeg_eq_zero (R := IntermediateField.adjoin F S)
      (A := algebraicClosure (IntermediateField.adjoin F S) Ω), add_zero]

theorem trdeg_adjoin_le_add {L : Type u} [Field L] [Algebra F L] [Algebra L Ω]
    [IsScalarTower F L Ω] {ι κ : Type*} (η : ι → Ω) (θ : κ → Ω)
    (h : ∀ i, η i ∈ Algebra.adjoin L (Set.range θ)) :
    Algebra.trdeg F (Algebra.adjoin F (Set.range η)) ≤
      Algebra.trdeg F L + Algebra.trdeg L (Algebra.adjoin L (Set.range θ)) := by
  have hsub : ∀ x ∈ Algebra.adjoin F (Set.range η),
      x ∈ (Algebra.adjoin L (Set.range θ)).restrictScalars F := by
    intro x hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨i, rfl⟩
    exact h i
  let f : Algebra.adjoin F (Set.range η) →ₐ[F] Algebra.adjoin L (Set.range θ) :=
    { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext rfl }
  have hf : Function.Injective f := fun x y hxy => by
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext h1
  have : FaithfulSMul L (Algebra.adjoin L (Set.range θ)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L _).injective
  rw [trdeg_add_eq F L (A := Algebra.adjoin L (Set.range θ))]
  exact trdeg_le_of_injective f hf

theorem exists_isAlgClosed_intermediateField [IsAlgClosed Ω] {ι : Type*} (u : ι → Ω) :
    ∃ L : IntermediateField F Ω, IsAlgClosed L ∧ (∀ i, u i ∈ L) ∧
      Algebra.trdeg F L = Algebra.trdeg F (Algebra.adjoin F (Set.range u)) := by
  let E₀ := IntermediateField.adjoin F (Set.range u)
  let L := algebraicClosure E₀ Ω
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed E₀
  let e : L ≃+* L.restrictScalars F :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e' : L.restrictScalars F ≃ₐ[F] L :=
    { e.symm with commutes' := fun _ => rfl }
  refine ⟨L.restrictScalars F, IsAlgClosed.of_ringEquiv L _ e, fun i => ?_, ?_⟩
  · exact mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨u i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ : E₀))
  · rw [← trdeg_algebraicClosure_adjoin]
    exact AlgEquiv.trdeg_eq e'

end B0169
