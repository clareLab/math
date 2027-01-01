module

public import B0200.Discriminant.LocalExponent
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

public section

namespace B0200

open NumberField IsDedekindDomain HeightOneSpectrum B0198.Arithmetic

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [NumberField F] [NumberField K]

variable (F K) in
theorem natAbs_discr_eq :
    (discr K).natAbs = Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) *
      (discr F).natAbs ^ Module.finrank F K :=
  natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)

variable (F K) in
theorem differentIdeal_ne_bot' : differentIdeal (𝓞 F) (𝓞 K) ≠ ⊥ := by
  intro h
  have e := natAbs_discr_eq F K
  rw [h, Ideal.absNorm_bot, zero_mul, Int.natAbs_eq_zero] at e
  exact discr_ne_zero K e

variable (F K) in
theorem relNorm_differentIdeal_ne_bot :
    Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K)) ≠ ⊥ := by
  rw [ne_eq, Ideal.relNorm_eq_bot_iff]
  exact differentIdeal_ne_bot' F K

theorem absNorm_eq_finprod {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    Ideal.absNorm I = ∏ᶠ p : HeightOneSpectrum (𝓞 F), Ideal.absNorm p.asIdeal ^ exponentAt p I := by
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
  rw [map_finprod _ (Ideal.hasFiniteMulSupport hI)]
  exact finprod_congr fun p => by rw [maxPowDividing_eq, map_pow]

theorem quadratic_discriminant (h2 : Module.finrank F K = 2) (x : Fˣ)
    (hxF : ¬ IsSquare x.val) (hxK : IsSquare (algebraMap F K x.val)) :
    let a : SquareClass F := QuotientGroup.mk x
    (∀ p : HeightOneSpectrum (𝓞 F),
      p.maxPowDividing (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) =
        p.asIdeal ^ discriminantExponent p (localClass (p.adicCompletion F) a)) ∧
    Ideal.absNorm (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) = discriminantNorm a ∧
    Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) = discriminantNorm a ∧
    (discr K).natAbs = (discr F).natAbs ^ 2 * discriminantNorm a := by
  intro a
  have he := exponentAt_relNorm_differentIdeal (K := K) h2 x hxF hxK
  have hN : Ideal.absNorm (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) =
      discriminantNorm a := by
    rw [absNorm_eq_finprod (relNorm_differentIdeal_ne_bot F K)]
    exact finprod_congr fun p => by rw [he p]
  have hN' : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) = discriminantNorm a := by
    rw [← hN, Ideal.absNorm_relNorm]
  refine ⟨fun p => by rw [maxPowDividing_eq, he p], hN, hN', ?_⟩
  rw [natAbs_discr_eq F K, hN', h2, mul_comm]

end B0200
