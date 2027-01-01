module

public import B0200.Discriminant.Conductor
public import B0200.Discriminant.Approximation
public import B0198.Arithmetic.Discriminant

public section

namespace B0200

open NumberField Polynomial IsDedekindDomain HeightOneSpectrum WithZero B0198.Arithmetic
open scoped WithZero

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [NumberField F] [NumberField K]

omit [NumberField K] in
theorem valuation_integers {D : 𝓞 F} (hD : D ≠ 0) (p : HeightOneSpectrum (𝓞 F)) :
    p.valuation F (algebraMap (𝓞 F) F D) = exp (-(exponentAt p (Ideal.span {D}) : ℤ)) := by
  rw [valuation_of_algebraMap, intValuation_eq p hD]

theorem discriminantExponent_le_exponentAt (h2 : Module.finrank F K = 2) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) {x : Fˣ} (hx : β ^ 2 = algebraMap F K x.val)
    (p : HeightOneSpectrum (𝓞 F)) :
    discriminantExponent p (localClass (p.adicCompletion F) (QuotientGroup.mk x)) ≤
      exponentAt p (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) := by
  obtain ⟨θ, hθ, hcond⟩ := exists_generator_prime_to h2 hβ p
  obtain ⟨hadj, D, hD, ⟨b, e, hDbe, -⟩, hy0, c, hc, hDc, -⟩ := generator_data h2 hβ hx θ hθ
  have hConductorExp := exponentAt_relNorm_conductor_add h2 p θ hadj hD hy0
  have hne : Ideal.relNorm (𝓞 F) (conductor (𝓞 F) θ) ≠ ⊥ := by
    intro h
    exact hcond (h ▸ bot_le)
  rw [exponentAt_eq_zero p hne hcond, zero_add] at hConductorExp
  rw [hConductorExp]
  have hDF : algebraMap (𝓞 F) F D ≠ 0 := by
    rw [hDc]
    exact mul_ne_zero (pow_ne_zero 2 hc) x.ne_zero
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hDF (map_zero _)
  set i := algebraMap F (p.adicCompletion F)
  have hint (r : 𝓞 F) : i (algebraMap (𝓞 F) F r) ∈ p.adicCompletionIntegers F :=
    (valuedAdicCompletion_eq_valuation' p _).trans_le (p.valuation_le_one r)
  apply Nat.sInf_le
  refine ⟨⟨_, hint b⟩, ⟨_, hint e⟩, Units.mk0 (i (algebraMap (𝓞 F) F D))
    ((map_ne_zero i).mpr hDF), ?_, ?_, ?_⟩
  · simp [hDbe]
    exact Or.inl (by rw [map_ofNat (algebraMap (𝓞 F) F) 4, map_ofNat i 4])
  · rw [localClass_mk]
    refine ((squareClass_eq _ _).mpr ⟨Units.mk0 (i c) ((map_ne_zero i).mpr hc), ?_⟩).symm
    ext
    simp [hDc]
    ring
  · exact (valuedAdicCompletion_eq_valuation' p (algebraMap (𝓞 F) F D)).trans
      (valuation_integers hD0 p)

theorem exponentAt_le_of_mem (h2 : Module.finrank F K = 2) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) {x : Fˣ} (hx : β ^ 2 = algebraMap F K x.val)
    (p : HeightOneSpectrum (𝓞 F)) {d : ℕ}
    (hd : d ∈ orderExponents p (localClass (p.adicCompletion F) (QuotientGroup.mk x))) :
    exponentAt p (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) ≤ d := by
  obtain ⟨t, u, z, hzt, hzcl, hzv⟩ := hd
  set i := algebraMap F (p.adicCompletion F)
  rw [localClass_mk] at hzcl
  obtain ⟨g, hg⟩ := (squareClass_eq _ _).mp hzcl.symm
  have hz' : i x.val * g.val ^ 2 = t.val ^ 2 - 4 * u.val := by
    rw [← hzt, hg]
    simp [i]
  have hz0 : t.val ^ 2 - 4 * u.val ≠ 0 := by
    rw [← hzt]
    exact z.ne_zero
  obtain ⟨t₀, c, hc0, ht₀, hu₀, hxc⟩ := exists_approximation p t u g.val hz' hz0
  obtain ⟨s₁, hs₁, a₁, ha₁⟩ := exists_mul_mem p ht₀
  obtain ⟨s₂, hs₂, a₂, ha₂⟩ := exists_mul_mem p hu₀
  set f := algebraMap F K
  set j := algebraMap (𝓞 F) F
  let θK : K := f (j s₁) * f (j s₂) * (f t₀ + f c * β) / 2
  have hs : s₁ * s₂ ∉ p.asIdeal := fun h => (p.isPrime.mem_or_mem h).elim hs₁ hs₂
  have hs0 : j (s₁ * s₂) ≠ 0 := by
    intro h
    apply hs
    rw [(IsFractionRing.injective (𝓞 F) F) (h.trans (map_zero j).symm)]
    exact zero_mem _
  have hP : (X ^ 2 + (C (-(s₂ * a₁)) * X + C (s₁ ^ 2 * s₂ * a₂)) : (𝓞 F)[X]).Monic :=
    monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))
  have hint : IsIntegral (𝓞 F) θK := by
    refine ⟨_, hP, ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply (𝓞 F) F K]
    change θK ^ 2 + (-(f (j s₂) * f (j a₁)) * θK + f (j s₁) ^ 2 * f (j s₂) * f (j a₂)) = 0
    rw [ha₁, ha₂]
    simp only [θK, map_mul, map_div₀, map_sub, map_pow, map_ofNat]
    linear_combination (f (j s₁) * f (j s₂) * f c) ^ 2 / 4 * hx
  set θ : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) θK hint
  have hθK : algebraMap (𝓞 K) K θ = θK := IsIntegralClosure.algebraMap_mk' _ _ _
  have hθ : algebraMap (𝓞 K) K θ ∉ Set.range f := by
    rintro ⟨r, hr⟩
    have h := coordinates_eq_zero hβ (u := j (s₁ * s₂) * t₀ / 2 - r)
      (v := j (s₁ * s₂) * c / 2) (by
        rw [hθK] at hr
        simp only [θK, map_sub, map_div₀, map_mul, map_ofNat] at hr ⊢
        linear_combination -hr)
    exact mul_ne_zero hs0 hc0 ((div_eq_zero_iff.mp h.2).resolve_right two_ne_zero)
  obtain ⟨hadj, D, hD, ⟨b, e, -, hyb⟩, hy0, c', hc', hDc', hyc'⟩ :=
    generator_data h2 hβ hx θ hθ
  have hy2 : algebraMap (𝓞 K) K (aeval θ (derivative (minpoly (𝓞 F) θ))) =
      2 * θK + f (j b) := by
    rw [hyb, map_add, map_mul, hθK, algebraMap_integers, map_ofNat]
  have hcoord := coordinates_unique hβ (u := j (s₁ * s₂) * t₀ + j b) (v := j (s₁ * s₂) * c)
    (u' := 0) (v' := c') (by
      rw [map_zero, zero_add, ← hyc', hy2]
      simp only [θK, map_mul, map_add]
      ring)
  have hDF : j D = (j (s₁ * s₂)) ^ 2 * (x.val * c ^ 2) := by
    rw [hDc', ← hcoord.2]
    ring
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm] at hDF
    exact mul_ne_zero (pow_ne_zero 2 hs0) (mul_ne_zero x.ne_zero (pow_ne_zero 2 hc0)) hDF
  have hval : p.valuation F (j D) = exp (-(d : ℤ)) := by
    rw [hDF, map_mul, map_pow, (valuation_eq_one_iff_notMem (K := F) p).mpr hs, one_pow,
      one_mul, hxc, ← hzt]
    exact hzv
  rw [valuation_integers hD0, exp_inj, neg_inj, Nat.cast_inj] at hval
  have hConductorExp := exponentAt_relNorm_conductor_add h2 p θ hadj hD hy0
  omega

theorem exponentAt_relNorm_differentIdeal (h2 : Module.finrank F K = 2) (x : Fˣ)
    (hxF : ¬ IsSquare x.val) (hxK : IsSquare (algebraMap F K x.val))
    (p : HeightOneSpectrum (𝓞 F)) :
    exponentAt p (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) =
      discriminantExponent p (localClass (p.adicCompletion F) (QuotientGroup.mk x)) := by
  obtain ⟨β, hβ2⟩ := hxK
  have hx : β ^ 2 = algebraMap F K x.val := by rw [hβ2, sq]
  have hβ : β ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, rfl⟩
    apply hxF
    refine ⟨r, (algebraMap F K).injective ?_⟩
    rw [map_mul, ← hβ2]
  exact le_antisymm (exponentAt_le_of_mem h2 hβ hx p (discriminantExponent_mem p _))
    (discriminantExponent_le_exponentAt h2 hβ hx p)

end B0200
