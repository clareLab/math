module

public import B0142.Detection.Comparison
public import B0142.Detection.Mixture
public import B0142.OneDim.NormalInverse

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set

theorem continuous_of_convexOn_log {f : ℝ → ℝ} (hf : ∀ z, 0 < f z)
    (hl : ConvexOn ℝ univ (fun z ↦ log (f z))) : Continuous f := by
  have h := hl.continuousOn isOpen_univ
  rw [continuousOn_univ] at h
  have e : f = fun z ↦ exp (log (f z)) := funext fun z ↦ (exp_log (hf z)).symm
  rw [e]
  exact h.rexp

theorem setIntegral_exp_shift (m : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, exp (m * x - m ^ 2 / 2) ∂gaussianReal 0 1 = (gaussianReal m 1).real s := by
  rw [gaussianReal_eq_withDensity m, measureReal_def, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (exp_pos _).le)
      (by fun_prop : Measurable fun x ↦ exp (m * x - m ^ 2 / 2)).aestronglyMeasurable]

theorem setIntegral_Iic_exp_shift (m c : ℝ) :
    ∫ x in Iic c, exp (m * x - m ^ 2 / 2) ∂gaussianReal 0 1 = normalCDF (c - m) := by
  rw [setIntegral_exp_shift m measurableSet_Iic, gaussianReal_real_Iic]

theorem integral_exp_shift (m : ℝ) :
    ∫ x, exp (m * x - m ^ 2 / 2) ∂gaussianReal 0 1 = 1 := by
  rw [← setIntegral_univ, setIntegral_exp_shift m MeasurableSet.univ, probReal_univ]

theorem gaussianReal_real_Iic_zero (c : ℝ) : (gaussianReal 0 1).real (Iic c) = normalCDF c := by
  rw [gaussianReal_real_Iic, sub_zero]

theorem gaussianReal_real_Ioi_zero (c : ℝ) :
    (gaussianReal 0 1).real (Ioi c) = 1 - normalCDF c := by
  rw [← compl_Iic, gaussianReal_real_Ioi, sub_zero]

theorem setIntegral_Iic_add_Ioi {k : ℝ → ℝ} (hk : Integrable k (gaussianReal 0 1)) (c : ℝ) :
    ∫ x in Iic c, k x ∂gaussianReal 0 1 + ∫ x in Ioi c, k x ∂gaussianReal 0 1 =
      ∫ x, k x ∂gaussianReal 0 1 := by
  rw [← compl_Iic]
  exact integral_add_compl measurableSet_Iic hk

theorem exists_crossing {f g : ℝ → ℝ} (hfc : Continuous f) (hgc : Continuous g)
    (hfm : Monotone f) (hga : Antitone g) (hfi : Integrable f (gaussianReal 0 1))
    (hgi : Integrable g (gaussianReal 0 1))
    (he : ∫ x, f x ∂gaussianReal 0 1 = ∫ x, g x ∂gaussianReal 0 1) :
    ∃ c, (∀ x ≤ c, f x ≤ g x) ∧ ∀ x, c ≤ x → g x ≤ f x := by
  have hD : Monotone fun x ↦ f x - g x := fun x y hxy ↦ sub_le_sub (hfm hxy) (hga hxy)
  have h0 : ∫ x, (f x - g x) ∂gaussianReal 0 1 = 0 := by rw [integral_sub hfi hgi, he, sub_self]
  have hγ : 0 < gaussianReal 0 1 univ := by rw [measure_univ]; exact one_pos
  have h1 : ∃ x, f x - g x ≤ 0 := by
    by_contra hall
    push Not at hall
    have := setIntegral_pos_of_pos (D := fun x ↦ f x - g x) MeasurableSet.univ
      (hfi.sub hgi).integrableOn
      (fun x _ ↦ hall x) hγ
    rw [setIntegral_univ, h0] at this
    exact lt_irrefl _ this
  have h2 : ∃ x, 0 ≤ f x - g x := by
    by_contra hall
    push Not at hall
    have := setIntegral_pos_of_pos (D := fun x ↦ -(f x - g x)) MeasurableSet.univ
      (hfi.sub hgi).neg.integrableOn
      (fun x _ ↦ neg_pos.2 (hall x)) hγ
    rw [setIntegral_univ, integral_neg, h0, neg_zero] at this
    exact lt_irrefl _ this
  obtain ⟨x₁, hx₁⟩ := h1
  obtain ⟨x₂, hx₂⟩ := h2
  obtain ⟨c, hc⟩ : ∃ c, f c - g c = 0 := by
    rcases le_total x₂ x₁ with h21 | h12
    · exact ⟨x₁, le_antisymm hx₁ (hx₂.trans (hD h21))⟩
    · obtain ⟨c, -, hc⟩ := intermediate_value_Icc h12 (hfc.sub hgc).continuousOn ⟨hx₁, hx₂⟩
      exact ⟨c, hc⟩
  refine ⟨c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := hD hx
    simp only at this
    linarith
  · have := hD hx
    simp only at this
    linarith

theorem setIntegral_Iic_le_of_monotone {f : ℝ → ℝ} (hfm : Monotone f)
    (hfi : Integrable f (gaussianReal 0 1)) (hf1 : ∫ x, f x ∂gaussianReal 0 1 = 1) (c : ℝ) :
    ∫ x in Iic c, f x ∂gaussianReal 0 1 ≤ normalCDF c := by
  have h1 : ∫ x in Iic c, f x ∂gaussianReal 0 1 ≤ f c * normalCDF c := by
    calc ∫ x in Iic c, f x ∂gaussianReal 0 1 ≤ ∫ _ in Iic c, f c ∂gaussianReal 0 1 :=
          setIntegral_mono_on hfi.integrableOn (integrable_const _).integrableOn measurableSet_Iic
            fun x hx ↦ hfm hx
      _ = f c * normalCDF c := by
          rw [setIntegral_const, gaussianReal_real_Iic_zero, smul_eq_mul, mul_comm]
  have h2 : f c * (1 - normalCDF c) ≤ ∫ x in Ioi c, f x ∂gaussianReal 0 1 := by
    calc f c * (1 - normalCDF c) = ∫ _ in Ioi c, f c ∂gaussianReal 0 1 := by
          rw [setIntegral_const, gaussianReal_real_Ioi_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ioi c, f x ∂gaussianReal 0 1 :=
          setIntegral_mono_on (integrable_const _).integrableOn hfi.integrableOn
            measurableSet_Ioi fun x hx ↦ hfm (le_of_lt hx)
  have hs := setIntegral_Iic_add_Ioi hfi c
  rw [hf1] at hs
  have hΦ := normalCDF_nonneg c
  have hΦ1 := normalCDF_lt_one c
  rcases le_total (f c) 1 with hc | hc
  · nlinarith
  · nlinarith

theorem le_setIntegral_Iic_of_antitone {g : ℝ → ℝ} (hga : Antitone g)
    (hgi : Integrable g (gaussianReal 0 1)) (hg1 : ∫ x, g x ∂gaussianReal 0 1 = 1) (c : ℝ) :
    normalCDF c ≤ ∫ x in Iic c, g x ∂gaussianReal 0 1 := by
  have h1 : g c * normalCDF c ≤ ∫ x in Iic c, g x ∂gaussianReal 0 1 := by
    calc g c * normalCDF c = ∫ _ in Iic c, g c ∂gaussianReal 0 1 := by
          rw [setIntegral_const, gaussianReal_real_Iic_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Iic c, g x ∂gaussianReal 0 1 :=
          setIntegral_mono_on (integrable_const _).integrableOn hgi.integrableOn
            measurableSet_Iic fun x hx ↦ hga hx
  have h2 : ∫ x in Ioi c, g x ∂gaussianReal 0 1 ≤ g c * (1 - normalCDF c) := by
    calc ∫ x in Ioi c, g x ∂gaussianReal 0 1 ≤ ∫ _ in Ioi c, g c ∂gaussianReal 0 1 :=
          setIntegral_mono_on hgi.integrableOn (integrable_const _).integrableOn measurableSet_Ioi
            fun x hx ↦ hga (le_of_lt hx)
      _ = g c * (1 - normalCDF c) := by
          rw [setIntegral_const, gaussianReal_real_Ioi_zero, smul_eq_mul, mul_comm]
  have hs := setIntegral_Iic_add_Ioi hgi c
  rw [hg1] at hs
  have hΦ := normalCDF_nonneg c
  have hΦ1 := normalCDF_lt_one c
  rcases le_total (g c) 1 with hc | hc
  · nlinarith
  · nlinarith

theorem sign_sub_exp {k : ℝ → ℝ} (hk : ∀ x, 0 < k x) (ℓ : ℝ → ℝ) (x : ℝ) :
    (k x - exp (ℓ x) < 0 ↔ log (k x) - ℓ x < 0) ∧
      (0 < k x - exp (ℓ x) ↔ 0 < log (k x) - ℓ x) := by
  constructor
  · rw [sub_neg, sub_neg, ← log_lt_log_iff (hk x) (exp_pos _), log_exp]
  · rw [sub_pos, sub_pos, ← log_lt_log_iff (exp_pos _) (hk x), log_exp]

theorem convexOn_log_sub_affine {k : ℝ → ℝ} (hl : ConvexOn ℝ univ (fun z ↦ log (k z))) (m : ℝ) :
    ConvexOn ℝ univ (fun x ↦ log (k x) - (m * x - m ^ 2 / 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hl.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hab' : a * m ^ 2 + b * m ^ 2 = m ^ 2 := by rw [← add_mul, hab, one_mul]
  nlinarith

end B0142
