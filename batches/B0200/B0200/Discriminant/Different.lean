module

public import B0200.Discriminant.Exponents
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.Basic

public section

namespace B0200

open NumberField Polynomial IsDedekindDomain

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [NumberField F] [NumberField K]

theorem finrank_integers : Module.finrank (𝓞 F) (𝓞 K) = Module.finrank F K :=
  (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm

omit [NumberField F] [NumberField K] in
theorem span_algebraMap (D : 𝓞 F) :
    Ideal.span {algebraMap (𝓞 F) (𝓞 K) D} = (Ideal.span {D}).map (algebraMap (𝓞 F) (𝓞 K)) := by
  rw [Ideal.map_span, Set.image_singleton]

theorem relNorm_span_algebraMap (D : 𝓞 F) :
    Ideal.relNorm (𝓞 F) (Ideal.span {algebraMap (𝓞 F) (𝓞 K) D}) =
      Ideal.span {D} ^ Module.finrank F K := by
  rw [span_algebraMap, Ideal.relNorm_algebraMap, finrank_integers]

theorem relNorm_conductor_mul (θ : 𝓞 K) (hθ : Algebra.adjoin F {algebraMap (𝓞 K) K θ} = ⊤) :
    Ideal.relNorm (𝓞 F) (conductor (𝓞 F) θ) *
        Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K)) =
      Ideal.relNorm (𝓞 F) (Ideal.span {aeval θ (derivative (minpoly (𝓞 F) θ))}) := by
  rw [← map_mul, conductor_mul_differentIdeal (𝓞 F) F K θ hθ]

theorem exponentAt_relNorm_conductor_add (h2 : Module.finrank F K = 2)
    (p : HeightOneSpectrum (𝓞 F)) (θ : 𝓞 K) (hθ : Algebra.adjoin F {algebraMap (𝓞 K) K θ} = ⊤)
    {D : 𝓞 F} (hD : algebraMap (𝓞 F) (𝓞 K) D = aeval θ (derivative (minpoly (𝓞 F) θ)) ^ 2)
    (hy : aeval θ (derivative (minpoly (𝓞 F) θ)) ≠ 0) :
    exponentAt p (Ideal.relNorm (𝓞 F) (conductor (𝓞 F) θ)) +
        exponentAt p (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) =
      exponentAt p (Ideal.span {D}) := by
  have H := relNorm_conductor_mul θ hθ
  generalize aeval θ (derivative (minpoly (𝓞 F) θ)) = y at H hD hy ⊢
  have hys : Ideal.span {y} ≠ ⊥ := by simpa using hy
  have hR : Ideal.relNorm (𝓞 F) (Ideal.span {y}) ≠ ⊥ := by
    rwa [ne_eq, Ideal.relNorm_eq_bot_iff]
  have hne := H ▸ hR
  rw [ne_eq, Ideal.mul_eq_bot, not_or] at hne
  have hD0 : Ideal.span {D} ≠ ⊥ := by
    intro h
    rw [Ideal.span_singleton_eq_bot] at h
    rw [h, map_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at hD
    exact hy hD
  have e1 := congrArg (exponentAt p) H
  rw [exponentAt_mul p hne.1 hne.2] at e1
  have hsq : Ideal.relNorm (𝓞 F) (Ideal.span {y}) ^ 2 = Ideal.span {D} ^ 2 := by
    rw [← map_pow, Ideal.span_singleton_pow, ← hD, relNorm_span_algebraMap, h2]
  have e2 := congrArg (exponentAt p) hsq
  rw [exponentAt_pow p hR, exponentAt_pow p hD0] at e2
  omega

end B0200
