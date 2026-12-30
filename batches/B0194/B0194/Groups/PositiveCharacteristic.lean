module

public import B0194.Groups.FiniteValuationFamily
public import B0194.Groups.ProjectiveValuation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace B0194

open MvPolynomial ProjectiveGeneralLinearGroupTwo

variable (k : Type*) [Field k]

theorem finite_valuation_family_of_adjoin (F : Type*) [Field F] [Finite F] [Algebra F k]
    (s : Set k) (hs : s.Finite) : HasFiniteValuationFamily (Algebra.adjoin F s) := by
  obtain ⟨d, g, hg, hf⟩ := exists_polynomial_subalgebra F k s hs
  let := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) F) (Algebra.adjoin F s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Module.Finite (MvPolynomial (Fin d) F) (Algebra.adjoin F s) := hf
  apply finite_valuation_family_of_finite (totalDegreeValuation (Fin d) F) _
    (finite_totalDegreeValuation _ _)
  intro x hx
  rw [totalDegreeValuation_apply hx]
  exact WithZero.coe_ne_zero

theorem finite_valuation_family_of_positive_characteristic (hc : ringChar k ≠ 0)
    (s : Set k) (hs : s.Finite) : HasFiniteValuationFamily (Subring.closure s) := by
  let p := ringChar k
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hc⟩
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  have h : Subring.closure s ≤ (Algebra.adjoin (ZMod p) s).toSubring :=
    Subring.closure_le.mpr Algebra.subset_adjoin
  exact (finite_valuation_family_of_adjoin k (ZMod p) s hs).of_injective
    (Subring.inclusion h) (Subring.inclusion_injective h)

theorem finite_stabilizers_of_positive_characteristic (hc : ringChar k ≠ 0)
    (L : Subgroup (ProjectiveGeneralLinearGroupTwo k)) (hl : L.FG) :
    HasFiniteStabilizerImages (MonoidHom.id L) := by
  obtain ⟨s, hs, f, hf, he⟩ := exists_lifts hl
  obtain ⟨_, v, hv⟩ := finite_valuation_family_of_positive_characteristic k hc s hs
  exact finite_stabilizers_of_valuations f hf he v hv

end B0194
