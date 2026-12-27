module

public import B0142.Detection.Contraction

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem mixtureDistance_nonneg (a h : ℝ) : 0 ≤ mixtureDistance a h := by
  rw [mixtureDistance_eq_integral_max]
  exact integral_nonneg fun x ↦ le_max_right _ _

theorem minimalMixtureDistance_le {a h : ℝ} (hh : h ∈ Icc 0 a) :
    minimalMixtureDistance a ≤ mixtureDistance a h :=
  csInf_le ⟨0, by
    rintro _ ⟨k, -, rfl⟩
    exact mixtureDistance_nonneg a k⟩ (mem_image_of_mem _ hh)

theorem mixtureDistance_smul_le_of_abs_le {a h θ : ℝ} (ha : 0 < a) (hh : |h| ≤ a)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : mixtureDistance (θ * a) (θ * h) ≤ mixtureDistance a h := by
  rcases hθ1.lt_or_eq with hθ1 | rfl
  · have hc : IsClosed {k : ℝ | mixtureDistance (θ * a) (θ * k) ≤ mixtureDistance a k} :=
      isClosed_le ((continuous_mixtureDistance _).comp (continuous_const_mul θ))
        (continuous_mixtureDistance a)
    have hsub : Ioo (-a) a ⊆ {k : ℝ | mixtureDistance (θ * a) (θ * k) ≤ mixtureDistance a k} :=
      fun k hk ↦ mixtureDistance_smul_le ha (abs_lt.2 hk) hθ0 hθ1
    have := hc.closure_subset_iff.2 hsub
    rw [closure_Ioo (by linarith : -a < a).ne] at this
    exact this (abs_le.1 hh)
  · simp

theorem minimalMixtureDistance_mono {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a') :
    minimalMixtureDistance a ≤ minimalMixtureDistance a' := by
  have ha' : 0 < a' := ha.trans_le haa
  obtain ⟨h', hh', he⟩ := exists_mixtureDistance_eq_min ha'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = a / a' := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ div_pos ha ha'
  have hθ1 : θ ≤ 1 := hθ ▸ (div_le_one ha').2 haa
  have hθa : θ * a' = a := by rw [hθ, div_mul_cancel₀ a ha'.ne']
  have hk : θ * h' ∈ Icc 0 a := by
    refine ⟨mul_nonneg hθ0.le hh'.1, ?_⟩
    rw [← hθa]
    exact mul_le_mul_of_nonneg_left hh'.2 hθ0.le
  calc minimalMixtureDistance a ≤ mixtureDistance a (θ * h') := minimalMixtureDistance_le hk
    _ = mixtureDistance (θ * a') (θ * h') := by rw [hθa]
    _ ≤ mixtureDistance a' h' := mixtureDistance_smul_le_of_abs_le ha'
        (abs_le.2 ⟨by linarith [hh'.1], hh'.2⟩) hθ0 hθ1
    _ = minimalMixtureDistance a' := he

theorem mixtureDensity_self (a x : ℝ) :
    mixtureDensity a a x = 2⁻¹ * (exp (2 * a * (x - a)) + 1) := by
  unfold mixtureDensity
  rw [show (a - a) * x - (a - a) ^ 2 / 2 = 0 by ring, exp_zero,
    show (a + a) * x - (a + a) ^ 2 / 2 = 2 * a * (x - a) by ring]

theorem mixtureDistance_self {a : ℝ} (ha : 0 < a) :
    mixtureDistance a a = normalCDF a - 1 / 2 := by
  have hgi := integrable_normalPDF_one_sub a a
  rw [mixtureDistance_eq_integral_max]
  have e : (fun x ↦ max (normalPDF x * (1 - mixtureDensity a a x)) 0) =
      (Iic a).indicator fun x ↦ normalPDF x * (1 - mixtureDensity a a x) := by
    funext x
    have hp := normalPDF_pos x
    by_cases hx : x ≤ a
    · rw [indicator_of_mem (mem_Iic.2 hx)]
      refine max_eq_left (mul_nonneg hp.le ?_)
      rw [mixtureDensity_self]
      have : exp (2 * a * (x - a)) ≤ 1 :=
        exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      linarith
    · rw [indicator_of_notMem (fun h' ↦ hx (mem_Iic.1 h'))]
      refine max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le ?_)
      rw [mixtureDensity_self]
      have : 1 ≤ exp (2 * a * (x - a)) :=
        one_le_exp (mul_nonneg (by linarith) (by linarith [not_le.1 hx]))
      linarith
  rw [e, integral_indicator measurableSet_Iic,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_cdfDifference a a x)
      hgi.integrableOn (tendsto_cdfDifference_atBot a a), sub_zero]
  unfold cdfDifference
  rw [show a - (a + a) = -a by ring, show a - (a - a) = a by ring, normalCDF_neg]
  ring

theorem minimalMixtureDistance_le_normalCDF {a : ℝ} (ha : 0 < a) :
    minimalMixtureDistance a ≤ normalCDF a - 1 / 2 :=
  (minimalMixtureDistance_le ⟨ha.le, le_rfl⟩).trans_eq (mixtureDistance_self ha)

end B0142
