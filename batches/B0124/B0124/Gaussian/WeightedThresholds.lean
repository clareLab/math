module

public import B0124.Gaussian.ThresholdUnion
public import B0124.Gaussian.BivariateNormal
public import B0124.Gaussian.Decomposition
public import B0124.Gaussian.Decorrelation
public import B0124.Gaussian.Threshold

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem abs_indicator_sub_indicator_le_one {α : Type*} (S T : Set α) (x : α) :
    |S.indicator (1 : α → ℝ) x - T.indicator 1 x| ≤ 1 := by
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [hS, hT]

theorem abs_indicator_Iic_sub (β₁ β₂ t : ℝ) :
    |(Iic β₁).indicator (1 : ℝ → ℝ) t - (Iic β₂).indicator 1 t| =
      (Iic (max β₁ β₂)).indicator 1 t - (Iic (min β₁ β₂)).indicator 1 t := by
  rcases le_total β₁ β₂ with h | h
  · rw [max_eq_right h, min_eq_left h]
    by_cases h1 : t ≤ β₁
    · have h2 : t ≤ β₂ := h1.trans h
      simp [h1, h2]
    · by_cases h2 : t ≤ β₂ <;> simp [h1, h2]
  · rw [max_eq_left h, min_eq_right h]
    by_cases h2 : t ≤ β₂
    · have h1 : t ≤ β₁ := h2.trans h
      simp [h1, h2]
    · by_cases h1 : t ≤ β₁ <;> simp [h1, h2]

theorem integral_abs_indicator_Iic_sub (β₁ β₂ : ℝ) :
    ∫ t, |(Iic β₁).indicator (1 : ℝ → ℝ) t - (Iic β₂).indicator 1 t| ∂gaussianReal 0 1 =
      |gaussianTail β₁ - gaussianTail β₂| := by
  have hi : ∀ β, Integrable ((Iic β).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) := fun β ↦
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  simp_rw [abs_indicator_Iic_sub]
  rw [integral_sub (hi _) (hi _),
    integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic,
    gaussianReal_real_Iic, gaussianReal_real_Iic]
  rcases le_total β₁ β₂ with h | h
  · rw [max_eq_right h, min_eq_left h,
      abs_of_nonneg (by linarith [antitone_gaussianTail h])]
    ring
  · rw [max_eq_left h, min_eq_right h,
      abs_of_nonpos (by linarith [antitone_gaussianTail h])]
    ring

theorem gaussianTail_sub_le_of_le {b Y₀ β₁ β₂ : ℝ} (hb : 0 ≤ b - Y₀ / b)
    (h1 : b - Y₀ / b ≤ β₁) (h12 : β₁ ≤ β₂) :
    gaussianTail β₁ - gaussianTail β₂ ≤ (β₂ - β₁) * phi (b - Y₀ / b) := by
  have h := gaussianTail_sub_le (z := β₂) (δ := β₂ - β₁) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (phi_le_phi hb h1) (by linarith))

theorem abs_gaussianTail_sub_le {b Y₀ β₁ β₂ : ℝ} (hb : 0 ≤ b - Y₀ / b)
    (h1 : b - Y₀ / b ≤ β₁) (h2 : b - Y₀ / b ≤ β₂) :
    |gaussianTail β₁ - gaussianTail β₂| ≤ |β₁ - β₂| * phi (b - Y₀ / b) := by
  rcases le_total β₁ β₂ with h | h
  · rw [abs_of_nonneg (by linarith [antitone_gaussianTail h]), abs_of_nonpos (by linarith)]
    have := gaussianTail_sub_le_of_le hb h1 h
    linarith
  · rw [abs_of_nonpos (by linarith [antitone_gaussianTail h]), abs_of_nonneg (by linarith)]
    have := gaussianTail_sub_le_of_le hb h2 h
    linarith

theorem phi_sub_div_le {b Y₀ : ℝ} (hb : 0 < b) : phi (b - Y₀ / b) ≤ exp Y₀ * phi b := by
  rw [phi_eq_mul_exp b (b - Y₀ / b)]
  have h : (b ^ 2 - (b - Y₀ / b) ^ 2) / 2 ≤ Y₀ := by
    have e : (b ^ 2 - (b - Y₀ / b) ^ 2) / 2 = Y₀ - (Y₀ / b) ^ 2 / 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (Y₀ / b)]
  calc phi b * exp ((b ^ 2 - (b - Y₀ / b) ^ 2) / 2) ≤ phi b * exp Y₀ :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 h) (phi_nonneg b)
    _ = exp Y₀ * phi b := mul_comm _ _

theorem abs_gaussianTail_sub_div_le {b Y₀ y₁ y₂ : ℝ} (hb : 0 < b) (hbY : Y₀ / b ≤ b)
    (h1 : |y₁| ≤ Y₀) (h2 : |y₂| ≤ Y₀) :
    |gaussianTail (b - y₁ / b) - gaussianTail (b - y₂ / b)| ≤
      exp Y₀ * phi b / b * |y₁ - y₂| := by
  have hle : ∀ y : ℝ, |y| ≤ Y₀ → b - Y₀ / b ≤ b - y / b := fun y hy ↦ by
    have := div_le_div_of_nonneg_right ((le_abs_self y).trans hy) hb.le
    linarith
  have h := abs_gaussianTail_sub_le (sub_nonneg.2 hbY) (hle y₁ h1) (hle y₂ h2)
  have e : |b - y₁ / b - (b - y₂ / b)| = |y₁ - y₂| / b := by
    rw [show b - y₁ / b - (b - y₂ / b) = -((y₁ - y₂) / b) by ring, abs_neg, abs_div,
      abs_of_pos hb]
  rw [e] at h
  calc |gaussianTail (b - y₁ / b) - gaussianTail (b - y₂ / b)|
      ≤ |y₁ - y₂| / b * phi (b - Y₀ / b) := h
    _ ≤ |y₁ - y₂| / b * (exp Y₀ * phi b) :=
        mul_le_mul_of_nonneg_left (phi_sub_div_le hb) (div_nonneg (abs_nonneg _) hb.le)
    _ = exp Y₀ * phi b / b * |y₁ - y₂| := by ring

theorem integral_abs_indicator_threshold_sub_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Differentiable ℝ ℓ) {Y₀ ℓ₀ : ℝ}
    (hY : ∀ x, |ℓ x| ≤ Y₀) (hD : ∀ x, ‖fderiv ℝ ℓ x‖ ≤ ℓ₀)
    (hinv : ∀ x (τ : ℝ), ℓ (x + τ • u) = ℓ x) {b θ : ℝ} (hb : 0 < b) (hbY : Y₀ / b ≤ b)
    (hθ : θ ∈ Icc 0 π) :
    ∫ p, |{p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ⟪u, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ (cos θ • p.1 + sin θ • p.2) / b}.indicator 1 p -
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ⟪u, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ p.1 / b}.indicator 1 p|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      exp Y₀ * phi b / b * (θ * ℓ₀) := by
  have hc : Continuous ℓ := hℓ.continuous
  set S₁ := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ⟪u, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ (cos θ • p.1 + sin θ • p.2) / b} with hS₁
  set S₂ := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ⟪u, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ p.1 / b} with hS₂
  have hS₁m : MeasurableSet S₁ := by
    rw [hS₁]
    exact measurableSet_le (by fun_prop : Continuous _).measurable
      (by fun_prop : Continuous _).measurable
  have hS₂m : MeasurableSet S₂ := by
    rw [hS₂]
    exact measurableSet_le (by fun_prop : Continuous _).measurable
      (by fun_prop : Continuous _).measurable
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ |S₁.indicator 1 (x, y) - S₂.indicator 1 (x, y)| with hF
  have hFm : Measurable (Function.uncurry F) :=
    continuous_abs.measurable.comp ((measurable_one.indicator hS₁m).sub
      (measurable_one.indicator hS₂m))
  have hF1 : ∀ x y, |F x y| ≤ 1 := fun x y ↦ by
    rw [hF, abs_abs]
    exact abs_indicator_sub_indicator_le_one S₁ S₂ (x, y)
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x y r ↦
    |(Iic (b - ℓ (cos θ • x + sin θ • y) / b)).indicator 1 r -
      (Iic (b - ℓ x / b)).indicator 1 r| with hf
  have hfm : ∀ x y, Measurable (f x y) := fun x y ↦
    continuous_abs.measurable.comp ((measurable_one.indicator measurableSet_Iic).sub
      (measurable_one.indicator measurableSet_Iic))
  have hf1 : ∀ x y r, |f x y r| ≤ 1 := fun x y r ↦ by
    rw [hf, abs_abs]
    exact abs_indicator_sub_indicator_le_one _ _ r
  have hkey : ∀ x y (t t' : ℝ), F (x + (t - ⟪u, x⟫) • u) (y + (t' - ⟪u, y⟫) • u) =
      f x y (cos θ * t + sin θ * t') := by
    intro x y t t'
    have hZ := smul_add_sub_inner_smul_add u x y t t' (cos θ) (sin θ)
    simp only [hF, hf, hS₁, hS₂, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic,
      Pi.one_apply, hZ,      inner_add_sub_inner_smul hu, apply_add_sub_inner_smul hinv]
  have hinner : ∀ x y, ∫ t, ∫ t', F (x + (t - ⟪u, x⟫) • u) (y + (t' - ⟪u, y⟫) • u)
      ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      |gaussianTail (b - ℓ (cos θ • x + sin θ • y) / b) - gaussianTail (b - ℓ x / b)| := by
    intro x y
    simp_rw [hkey]
    rw [integral_integral_add_eq (hfm x y) (hf1 x y), cos_sq_add_sin_sq, sqrt_one]
    simp_rw [one_mul]
    exact integral_abs_indicator_Iic_sub _ _
  have hprod : ∀ {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ},
      Measurable (Function.uncurry G) → ∀ {C : ℝ}, (∀ x y, |G x y| ≤ C) →
      ∫ p, G p.1 p.2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ x, ∫ y, G x y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∂stdGaussian
        (EuclideanSpace ℝ (Fin n)) := fun hG C hC ↦
    integral_prod _ (integrable_of_abs_le_of_measurable hG fun p ↦ hC p.1 p.2)
  set K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x y ↦
    |gaussianTail (b - ℓ (cos θ • x + sin θ • y) / b) - gaussianTail (b - ℓ x / b)| with hK
  have hKm : Measurable (Function.uncurry K) := by
    have : Continuous (Function.uncurry K) := by
      simp only [hK, Function.uncurry_def]
      have := continuous_gaussianTail
      fun_prop
    exact this.measurable
  have hK1 : ∀ x y, |K x y| ≤ 1 := fun x y ↦ by
    rw [hK, abs_abs, abs_le]
    constructor <;> linarith [gaussianTail_nonneg (b - ℓ (cos θ • x + sin θ • y) / b),
      gaussianTail_le_one (b - ℓ (cos θ • x + sin θ • y) / b), gaussianTail_nonneg (b - ℓ x / b),
      gaussianTail_le_one (b - ℓ x / b)]
  have hstep : ∫ p, |S₁.indicator 1 p - S₂.indicator 1 p|
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ p, K p.1 p.2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have e1 : ∫ p, |S₁.indicator 1 p - S₂.indicator 1 p|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∫ p, F p.1 p.2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := rfl
    rw [e1, hprod hFm hF1, hprod hKm hK1,
      integral_integral_eq_integral_add_sub_inner_smul hu hFm hF1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦
      hinner x y))
  rw [hstep]
  have hdm : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |ℓ (cos θ • p.1 + sin θ • p.2) - ℓ p.1| := by
    have : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |ℓ (cos θ • p.1 + sin θ • p.2) - ℓ p.1| := by fun_prop
    exact this.measurable
  have hdi : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |ℓ (cos θ • p.1 + sin θ • p.2) - ℓ p.1|)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    integrable_of_abs_le_of_measurable hdm fun p ↦ by
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hY _) (hY _))
  calc ∫ p, K p.1 p.2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))
      ≤ ∫ p, exp Y₀ * phi b / b * |ℓ (cos θ • p.1 + sin θ • p.2) - ℓ p.1|
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        refine integral_mono (integrable_of_abs_le_of_measurable
          (hKm.comp measurable_id) fun p ↦ hK1 p.1 p.2) (hdi.const_mul _) fun p ↦ ?_
        exact abs_gaussianTail_sub_div_le hb hbY (hY _) (hY _)
    _ = exp Y₀ * phi b / b * ∫ p, |ℓ (cos θ • p.1 + sin θ • p.2) - ℓ p.1|
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin n))) := integral_const_mul _ _
    _ ≤ exp Y₀ * phi b / b * (θ * ℓ₀) :=
        mul_le_mul_of_nonneg_left (integral_abs_sub_rotation_le hℓ hD hθ)
          (div_nonneg (mul_nonneg (exp_pos _).le (phi_nonneg b)) hb.le)

theorem indicator_forall_sub_sum_le {α : Type*} {k : ℕ} (S T : Fin k → Set α) (x : α) :
    {x | ∀ i, x ∈ T i}.indicator (1 : α → ℝ) x - ∑ i, |(S i).indicator 1 x - (T i).indicator 1 x| ≤
      {x | ∀ i, x ∈ S i}.indicator 1 x := by
  have hsum : 0 ≤ ∑ i, |(S i).indicator (1 : α → ℝ) x - (T i).indicator 1 x| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  by_cases hS : ∀ i, x ∈ S i
  · rw [indicator_of_mem (show x ∈ {x | ∀ i, x ∈ S i} from hS)]
    by_cases hT : ∀ i, x ∈ T i
    · rw [indicator_of_mem (show x ∈ {x | ∀ i, x ∈ T i} from hT)]
      linarith
    · rw [indicator_of_notMem (show x ∉ {x | ∀ i, x ∈ T i} from hT)]
      simp only [Pi.one_apply]
      linarith
  · rw [indicator_of_notMem (show x ∉ {x | ∀ i, x ∈ S i} from hS)]
    by_cases hT : ∀ i, x ∈ T i
    · obtain ⟨i₀, hi₀⟩ := not_forall.1 hS
      have hterm : |(S i₀).indicator (1 : α → ℝ) x - (T i₀).indicator 1 x| = 1 := by
        rw [indicator_of_notMem hi₀, indicator_of_mem (hT i₀)]
        simp
      have hle := Finset.single_le_sum
        (f := fun i ↦ |(S i).indicator (1 : α → ℝ) x - (T i).indicator 1 x|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
      rw [indicator_of_mem (show x ∈ {x | ∀ i, x ∈ T i} from hT)]
      simp only [Pi.one_apply] at hle ⊢
      linarith
    · rw [indicator_of_notMem (show x ∉ {x | ∀ i, x ∈ T i} from hT)]
      linarith

theorem exists_le_measureReal_forall_inner_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ (d k : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin d)) (z : Fin k → ℝ),
      (∀ i, ‖u i‖ = 1) → (∀ i, T ≤ z i) →
      exp (-∑ i, gaussianTail (z i)) - ε ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ ≤ z i} := by
  obtain ⟨T, hT⟩ := measureReal_exists_lt_inner_le ε hε
  refine ⟨T, fun d k u z hu hz ↦ ?_⟩
  have h := hT d k u z hu hz
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∃ i, z i < ⟪u i, x⟫} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u i, x⟫).measurable
  have e : {x : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪u i, x⟫ ≤ z i} =
      {x | ∃ i, z i < ⟪u i, x⟫}ᶜ := by
    ext x
    simp [not_lt]
  rw [e, measureReal_compl hm, probReal_univ]
  linarith

theorem abs_gaussianTail_le_one (z : ℝ) : |gaussianTail z| ≤ 1 :=
  abs_le.2 ⟨by linarith [gaussianTail_nonneg z], gaussianTail_le_one z⟩

theorem integral_indicator_forall_inner_le_ge {k : ℕ} {u : Fin k → EuclideanSpace ℝ (Fin n)}
    {β : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hβ : ∀ i, Measurable (β i)) {c s v ε T : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε)
    (hT : ∀ z : Fin k → ℝ, (∀ i, T ≤ z i) → exp (-∑ i, gaussianTail (z i)) - ε ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ∀ i, ⟪u i, x⟫ ≤ z i})
    (hTv : ∀ g, (∀ i, ⟪u i, g⟫ ≤ v) → ∀ i, T ≤ (β i g - c * ⟪u i, g⟫) / s) :
    ∫ g, exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) - ε -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | ∃ i, v < ⟪u i, g⟫} ≤
      ∫ p, {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ i, ⟪u i, c • p.1 + s • p.2⟫ ≤ β i p.1}.indicator 1 p
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set S := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ∀ i, ⟪u i, c • p.1 + s • p.2⟫ ≤ β i p.1} with hS
  have hSm : MeasurableSet S := by
    rw [hS, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪u i, c • p.1 + s • p.2⟫).measurable ((hβ i).comp measurable_fst)
  set Ω := {g : EuclideanSpace ℝ (Fin n) | ∃ i, v < ⟪u i, g⟫} with hΩ
  have hΩm : MeasurableSet Ω := by
    rw [hΩ, ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
      (by fun_prop : Continuous fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪u i, g⟫).measurable
  have hRm : ∀ g, MeasurableSet
      {h : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s} := fun g ↦ by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (by fun_prop : Continuous fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪u i, h⟫).measurable
      measurable_const
  have hmem : ∀ g h, (g, h) ∈ S ↔
      h ∈ {h : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s} := by
    intro g h
    simp only [hS, mem_ofPred_eq, inner_add_right, real_inner_smul_right]
    refine forall_congr' fun i ↦ ?_
    rw [le_div_iff₀ hs]
    constructor <;> intro h' <;> linarith
  have hin : ∀ g, ∫ h, S.indicator 1 (g, h) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s} := fun g ↦ by
    rw [← integral_indicator_one (hRm g)]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have hSi : Integrable
      (S.indicator (1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hΛm : Measurable fun g ↦ ∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s) :=
    Finset.measurable_sum _ fun i _ ↦ continuous_gaussianTail.measurable.comp
      (((hβ i).sub (measurable_const.mul (by fun_prop : Continuous fun g :
        EuclideanSpace ℝ (Fin n) ↦ ⟪u i, g⟫).measurable)).div_const s)
  have hΛ0 : ∀ g, 0 ≤ ∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s) := fun g ↦
    Finset.sum_nonneg fun i _ ↦ gaussianTail_nonneg _
  have hE : Integrable (fun g ↦ exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_of_abs_le_of_measurable (measurable_exp.comp hΛm.neg) fun g ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (neg_nonpos.2 (hΛ0 g))
  have hpt : ∀ g, exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)) - ε - Ω.indicator 1 g ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s} := by
    intro g
    have hind : 0 ≤ Ω.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) g :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) g
    by_cases hg : ∀ i, ⟪u i, g⟫ ≤ v
    · have := hT _ (hTv g hg)
      linarith
    · obtain ⟨i, hi⟩ := not_forall.1 hg
      have hgΩ : g ∈ Ω := ⟨i, not_le.1 hi⟩
      rw [indicator_of_mem hgΩ, Pi.one_apply]
      have h1 := exp_le_one_iff.2 (neg_nonpos.2 (hΛ0 g))
      linarith [measureReal_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
        (s := {h | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s})]
  have hlhs : ∫ g, (exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)) - ε - Ω.indicator 1 g)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ g, exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) - ε -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ω := by
    rw [integral_sub (f := fun g ↦ exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)) - ε)
        (g := Ω.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) (hE.sub (integrable_const ε))
        ((integrable_const (1 : ℝ)).indicator hΩm),
      integral_sub (f := fun g ↦ exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)))
        (g := fun _ ↦ ε) hE (integrable_const ε), integral_const, integral_indicator_one hΩm]
    simp
  calc ∫ g, exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) - ε -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ω
      = ∫ g, (exp (-∑ i, gaussianTail ((β i g - c * ⟪u i, g⟫) / s)) - ε - Ω.indicator 1 g)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := hlhs.symm
    _ ≤ ∫ g, (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {h | ∀ i, ⟪u i, h⟫ ≤ (β i g - c * ⟪u i, g⟫) / s}
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_mono ((hE.sub (integrable_const ε)).sub
          ((integrable_const (1 : ℝ)).indicator hΩm))
          (hSi.integral_prod_left.congr (ae_of_all _ hin)) hpt
    _ = ∫ g, ∫ h, S.indicator 1 (g, h) ∂stdGaussian (EuclideanSpace ℝ (Fin n))
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        (integral_congr_ae (ae_of_all _ hin)).symm
    _ = ∫ p, S.indicator 1 p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := (integral_prod _ hSi).symm

theorem integral_gaussianTail_sub_inner_div {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {β : EuclideanSpace ℝ (Fin n) → ℝ} (hβ : Measurable β)
    (hinv : ∀ x (τ : ℝ), β (x + τ • u) = β x) {c s : ℝ} (hc : c ^ 2 < 1)
    (hs : √(1 - c ^ 2) = s) :
    ∫ g, gaussianTail ((β g - c * ⟪u, g⟫) / s) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, gaussianTail (β x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hm : Measurable fun g ↦ gaussianTail ((β g - c * ⟪u, g⟫) / s) :=
    continuous_gaussianTail.measurable.comp ((hβ.sub (measurable_const.mul
      (by fun_prop : Continuous fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪u, g⟫).measurable)).div_const s)
  rw [integral_eq_integral_add_sub_inner_smul hu
    (integrable_of_abs_le_of_measurable hm fun g ↦ abs_gaussianTail_le_one _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inner_add_sub_inner_smul hu, apply_add_sub_inner_smul hinv]
  rw [← hs]
  exact integral_gaussianTail_correlated hc (β x)

theorem gaussianTail_sub_div_le {b Y₀ y : ℝ} (hb : 0 < b) (hY : Y₀ * b⁻¹ ^ 2 < 1)
    (hbY : Y₀ / b < b) (hy : |y| ≤ Y₀) :
    gaussianTail (b - y / b) ≤ (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * gaussianTail b * exp y := by
  have hyY : y ≤ Y₀ := (le_abs_self y).trans hy
  have hx : 0 < b + -y / b := by
    have h1 : y / b ≤ Y₀ / b := div_le_div_of_nonneg_right hyY hb.le
    have h2 : -y / b = -(y / b) := neg_div b y
    linarith
  have h := gaussianTail_add_div_le hb hx
  have e : b + -y / b = b - y / b := by ring
  rw [div_le_iff₀ (gaussianTail_pos b), e] at h
  have hd1 : 0 < 1 - Y₀ * b⁻¹ ^ 2 := by linarith
  have hd2 : 1 - Y₀ * b⁻¹ ^ 2 ≤ 1 + -y * b⁻¹ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show -Y₀ ≤ -y by linarith) (sq_nonneg b⁻¹)
    linarith
  have hb1 : 0 < b⁻¹ + 1 := add_pos (inv_pos.2 hb) one_pos
  have hA : (b⁻¹ + 1) / (1 + -y * b⁻¹ ^ 2) * exp (-(-y) - (-y) ^ 2 * b⁻¹ ^ 2 / 2) ≤
      (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * exp y := by
    have hq : 0 ≤ (-y) ^ 2 * b⁻¹ ^ 2 / 2 := by positivity
    exact mul_le_mul (div_le_div_of_nonneg_left hb1.le hd1 hd2) (exp_le_exp.2 (by linarith))
      (exp_pos _).le (div_nonneg hb1.le hd1.le)
  calc gaussianTail (b - y / b)
      ≤ (b⁻¹ + 1) / (1 + -y * b⁻¹ ^ 2) * exp (-(-y) - (-y) ^ 2 * b⁻¹ ^ 2 / 2) *
          gaussianTail b := h
    _ ≤ (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * exp y * gaussianTail b :=
        mul_le_mul_of_nonneg_right hA (gaussianTail_pos b).le
    _ = (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * gaussianTail b * exp y := by ring

theorem exp_neg_sub_mul_le {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) :
    exp (-m) - ω * m ≤ exp (-((1 + ω) * m)) := by
  have e : exp (-((1 + ω) * m)) = exp (-m) * exp (-(ω * m)) := by
    rw [← exp_add]
    congr 1
    ring
  have h1 := add_one_le_exp (-(ω * m))
  have h2 : exp (-m) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 : 0 < exp (-m) := exp_pos _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_le_mul_of_nonneg_right h2 (mul_nonneg hω hm)]

theorem half_le_sub_div_sub_mul {b c Y₀ y v : ℝ} (hb : 4 ≤ b) (hbY : 2 * (Y₀ + 1) ≤ b)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 - 2 / b + 5 / (6 * b ^ 2)) (hy : y ≤ Y₀) (hv : v ≤ b + 1 / 2) :
    1 / 2 ≤ b - y / b - c * v := by
  have hb0 : 0 < b := by linarith
  have h1 : y / b ≤ 1 / 2 := by
    rw [div_le_iff₀ hb0]
    linarith
  have h2 : c * v ≤ c * (b + 1 / 2) := mul_le_mul_of_nonneg_left hv hc0
  have h3 : c * (b + 1 / 2) ≤ (1 - 2 / b + 5 / (6 * b ^ 2)) * (b + 1 / 2) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : (1 - 2 / b + 5 / (6 * b ^ 2)) * (b + 1 / 2) =
      b - 3 / 2 - 1 / (6 * b) + 5 / (12 * b ^ 2) := by
    field_simp
    ring
  have h5 : 5 / (12 * b ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hb0 2))]
    nlinarith
  have h6 : 0 ≤ 1 / (6 * b) := div_nonneg zero_le_one (by linarith)
  linarith

theorem le_measureReal_forall_inner_le_sub_div {Y₀ ℓ₀ ε : ℝ} (hY₀ : 0 ≤ Y₀) (hℓ₀ : 0 ≤ ℓ₀)
    (hε : 0 < ε) :
    ∃ b₀ : ℝ, ∀ (b : ℝ) (k n : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin n))
      (ℓ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ), b₀ ≤ b → gaussianTail b = 1 / k →
      (∀ i, ‖u i‖ = 1) → (∀ i, Differentiable ℝ (ℓ i)) → (∀ i x, |ℓ i x| ≤ Y₀) →
      (∀ i x, ‖fderiv ℝ (ℓ i) x‖ ≤ ℓ₀) → (∀ i x (τ : ℝ), ℓ i (x + τ • u i) = ℓ i x) →
      exp (-((∑ i, ∫ x, exp (ℓ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / k)) - ε ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ∀ i, ⟪u i, x⟫ ≤ b - ℓ i x / b} := by
  obtain ⟨T, hT⟩ := exists_le_measureReal_forall_inner_le (ε := ε / 4) (by linarith)
  have h1 : Tendsto (fun b : ℝ ↦ exp (-(b / 2))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
  have h2 : Tendsto (fun b : ℝ ↦ (1 + b⁻¹) * exp Y₀ * (2 / √b * ℓ₀)) atTop (𝓝 0) := by
    have hs : Tendsto (fun b : ℝ ↦ 2 / √b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have := (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).mul_const
      (exp Y₀)).mul
      (hs.mul_const ℓ₀)
    convert this using 2
    simp
  have h3 : Tendsto (fun b : ℝ ↦ ((b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) - 1) * exp Y₀) atTop
      (𝓝 0) := by
    have := (((tendsto_inv_atTop_zero.add_const 1).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Y₀)).mul (tendsto_inv_atTop_zero.pow 2))) (by simp)).sub_const
        1).mul_const (exp Y₀)
    convert this using 2
    simp
  have hev := (h1.add (h2.add h3)).eventually
    (eventually_le_nhds (by linarith : (0 : ℝ) + (0 + 0) < 3 * ε / 4))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (hev.and ((eventually_ge_atTop 4).and
    ((eventually_ge_atTop (2 * (Y₀ + 1))).and (tendsto_sqrt_atTop.eventually_ge_atTop (4 * T)))))
  refine ⟨b₀, fun b k n u ℓ hb hk hu hℓ hY hD hinv ↦ ?_⟩
  obtain ⟨herr, hb4, hbY, hbT⟩ := hb₀ b hb
  have hb0 : 0 < b := by linarith
  have hk0 : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hk
      exact absurd hk (gaussianTail_pos b).ne'
    · exact_mod_cast h0
  have hsb : 2 ≤ √b := by
    have e : √4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← e]
    exact sqrt_le_sqrt hb4
  have hsb0 : √b ≠ 0 := (sqrt_pos.2 hb0).ne'
  set θ := 2 / √b with hθ
  have hθ0 : 0 < θ := div_pos two_pos (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    exact hsb
  have hθsq : θ ^ 2 = 4 / b := by
    rw [hθ, div_pow, sq_sqrt hb0.le]
    norm_num
  have hπ := pi_gt_three
  have hθπ : θ ∈ Icc 0 π := ⟨hθ0.le, by linarith⟩
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsθ : sin θ ≤ θ := sin_le hθ0.le
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcs : √(1 - cos θ ^ 2) = sin θ :=
    (sin_eq_sqrt_one_sub_cos_sq hθ0.le (by linarith)).symm
  have hc2 : cos θ ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq θ]
  have hcb : cos θ ≤ 1 - 2 / b + 5 / (6 * b ^ 2) := by
    have h := (abs_le.1 (cos_bound (abs_le.2 ⟨by linarith, hθ1⟩))).2
    rw [abs_of_pos hθ0, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθsq] at h
    have e1 : (4 / b) ^ 2 * (5 / 96) = 5 / (6 * b ^ 2) := by
      field_simp
      ring
    have e2 : 4 / b / 2 = 2 / b := by ring
    linarith
  have hYb : Y₀ / b < b := by
    rw [div_lt_iff₀ hb0]
    nlinarith
  have hYb2 : Y₀ * b⁻¹ ^ 2 < 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hb0 2)]
    nlinarith
  have hℓc : ∀ i, Continuous (ℓ i) := fun i ↦ (hℓ i).continuous
  have hℓm : ∀ i, Measurable (ℓ i) := fun i ↦ (hℓc i).measurable
  have hTm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪u i, x⟫ ≤ b - ℓ i x / b} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u i, x⟫).measurable
      ((measurable_const.sub ((hℓm i).div_const b)))
  have hZm : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      cos θ • p.1 + √(1 - cos θ ^ 2) • p.2 := by fun_prop
  set S₁ : Fin k → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun i ↦
    {p | ⟪u i, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ i (cos θ • p.1 + sin θ • p.2) / b} with hS₁
  set S₂ : Fin k → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun i ↦
    {p | ⟪u i, cos θ • p.1 + sin θ • p.2⟫ ≤ b - ℓ i p.1 / b} with hS₂
  have hS₁m : ∀ i, MeasurableSet (S₁ i) := fun i ↦ by
    have := hℓc i
    exact measurableSet_le (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ ⟪u i, cos θ • p.1 + sin θ • p.2⟫).measurable
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        b - ℓ i (cos θ • p.1 + sin θ • p.2) / b).measurable
  have hS₂m : ∀ i, MeasurableSet (S₂ i) := fun i ↦ by
    have := hℓc i
    exact measurableSet_le (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ ⟪u i, cos θ • p.1 + sin θ • p.2⟫).measurable
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        b - ℓ i p.1 / b).measurable
  have hI₁m : MeasurableSet {p | ∀ i, p ∈ S₁ i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter hS₁m
  have hI₂m : MeasurableSet {p | ∀ i, p ∈ S₂ i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter hS₂m
  have hA : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | ∀ i, ⟪u i, x⟫ ≤ b - ℓ i x / b} =
      ∫ p, {p | ∀ i, p ∈ S₁ i}.indicator 1 p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← integral_indicator_one hTm]
    conv_lhs => rw [← map_prod_add_stdGaussian (n := n) (ρ := cos θ)
      ⟨neg_one_le_cos θ, cos_le_one θ⟩]
    rw [integral_map hZm.aemeasurable (measurable_one.indicator hTm).aestronglyMeasurable, hcs]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Set.indicator_apply, mem_ofPred_eq, hS₁, Pi.one_apply]
  have hint : ∀ {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}, Measurable F →
      (∀ p, |F p| ≤ 1) → Integrable F ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) := fun hF hF1 ↦
    integrable_of_abs_le_of_measurable hF hF1
  set Δ : Fin k → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun i p ↦
    |(S₁ i).indicator 1 p - (S₂ i).indicator 1 p| with hΔ
  have hdm : ∀ i, Measurable (Δ i) :=
    fun i ↦ continuous_abs.measurable.comp ((measurable_one.indicator (hS₁m i)).sub
      (measurable_one.indicator (hS₂m i)))
  have hdi : ∀ i, Integrable (Δ i)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    fun i ↦ hint (hdm i) fun p ↦ by
      rw [hΔ, abs_abs]
      exact abs_indicator_sub_indicator_le_one _ _ p
  have hI₂i : Integrable ({p | ∀ i, p ∈ S₂ i}.indicator
      (1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_const (1 : ℝ)).indicator hI₂m
  have hI₁i : Integrable ({p | ∀ i, p ∈ S₁ i}.indicator
      (1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_const (1 : ℝ)).indicator hI₁m
  have hB : ∫ p, {p | ∀ i, p ∈ S₂ i}.indicator 1 p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) -
      ∑ i, ∫ p, Δ i p
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ p, {p | ∀ i, p ∈ S₁ i}.indicator 1 p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← integral_finsetSum _ fun i _ ↦ hdi i,
      ← integral_sub (f := {p | ∀ i, p ∈ S₂ i}.indicator 1) (g := fun p ↦ ∑ i, Δ i p) hI₂i
        (integrable_finsetSum _ fun i _ ↦ hdi i)]
    exact integral_mono (hI₂i.sub (integrable_finsetSum _ fun i _ ↦ hdi i)) hI₁i
      fun p ↦ indicator_forall_sub_sum_le S₁ S₂ p
  have hC : ∑ i, ∫ p, Δ i p
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (1 + b⁻¹) * exp Y₀ * (θ * ℓ₀) := by
    calc ∑ i, ∫ p, Δ i p
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))
        ≤ ∑ _i : Fin k, exp Y₀ * phi b / b * (θ * ℓ₀) := Finset.sum_le_sum fun i _ ↦
          integral_abs_indicator_threshold_sub_le (hu i) (hℓ i) (hY i) (hD i) (hinv i) hb0
            hYb.le hθπ
      _ = phi b / (b * gaussianTail b) * (exp Y₀ * (θ * ℓ₀)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk]
          field_simp
      _ ≤ (1 + b⁻¹) * (exp Y₀ * (θ * ℓ₀)) := mul_le_mul_of_nonneg_right
          (phi_div_mul_gaussianTail_le hb0) (mul_nonneg (exp_pos _).le (mul_nonneg hθ0.le hℓ₀))
      _ = (1 + b⁻¹) * exp Y₀ * (θ * ℓ₀) := by ring
  set Λ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦
    ∑ i, gaussianTail ((b - ℓ i g / b - cos θ * ⟪u i, g⟫) / sin θ) with hΛ
  set Ω := {g : EuclideanSpace ℝ (Fin n) | ∃ i, b + 1 / 2 < ⟪u i, g⟫} with hΩ
  have hD' : ∫ g, exp (-Λ g) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) - ε / 4 -
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ω ≤
      ∫ p, {p | ∀ i, p ∈ S₂ i}.indicator 1 p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine integral_indicator_forall_inner_le_ge (β := fun i g ↦ b - ℓ i g / b)
      (fun i ↦ measurable_const.sub ((hℓm i).div_const b)) hs0 (by linarith)
      (fun z hz ↦ hT n k u z hu hz) (fun g hg i ↦ ?_)
    have hN := half_le_sub_div_sub_mul hb4 hbY hc0 hcb ((le_abs_self _).trans (hY i g)) (hg i)
    calc T ≤ √b / 4 := by linarith
      _ = 1 / 2 / θ := by
          rw [hθ]
          field_simp
          ring
      _ ≤ 1 / 2 / sin θ := div_le_div_of_nonneg_left (by norm_num) hs0 hsθ
      _ ≤ (b - ℓ i g / b - cos θ * ⟪u i, g⟫) / sin θ := div_le_div_of_nonneg_right hN hs0.le
  have hE : (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ω ≤ exp (-(b / 2)) := by
    rw [hΩ, ofPred_exists]
    calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real (⋃ i, {g | b + 1 / 2 < ⟪u i, g⟫})
        ≤ ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | b + 1 / 2 < ⟪u i, g⟫} :=
          measureReal_iUnion_fintype_le _
      _ = k * gaussianTail (b + 1 / 2) := by
          simp only [stdGaussian_real_inner_gt (hu _), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ k * (exp (-(b * (1 / 2))) * gaussianTail b) :=
          mul_le_mul_of_nonneg_left (gaussianTail_add_le (by norm_num)) hk0.le
      _ = exp (-(b / 2)) := by
          rw [hk, mul_one_div]
          field_simp
  have hΛm : Measurable Λ := Finset.measurable_sum _ fun i _ ↦
    continuous_gaussianTail.measurable.comp (((measurable_const.sub ((hℓm i).div_const b)).sub
      (measurable_const.mul (by fun_prop : Continuous fun g :
        EuclideanSpace ℝ (Fin n) ↦ ⟪u i, g⟫).measurable)).div_const _)
  have hΛ0 : ∀ g, 0 ≤ Λ g := fun g ↦ Finset.sum_nonneg fun i _ ↦ gaussianTail_nonneg _
  have hΛi : Integrable Λ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_of_abs_le_of_measurable (C := (k : ℝ)) hΛm fun g ↦ by
      rw [abs_of_nonneg (hΛ0 g)]
      show ∑ i, gaussianTail ((b - ℓ i g / b - cos θ * ⟪u i, g⟫) / sin θ) ≤ k
      exact (Finset.sum_le_sum fun i _ ↦ gaussianTail_le_one _).trans_eq (by simp)
  have hexpΛ : Integrable (fun g ↦ exp (-Λ g)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_of_abs_le_of_measurable (measurable_exp.comp hΛm.neg) fun g ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (neg_nonpos.2 (hΛ0 g))
  have hF : exp (-∫ g, Λ g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ g, exp (-Λ g) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := exp_neg_integral_le hΛi hexpΛ
  set ω := (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) - 1 with hω
  set m := (∑ i, ∫ x, exp (ℓ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / k with hm
  have hexpi : ∀ i, Integrable (fun x ↦ exp (ℓ i x)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ integrable_of_abs_le_of_measurable (measurable_exp.comp (hℓm i)) fun x ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 ((le_abs_self _).trans (hY i x))
  have hG : ∫ g, Λ g ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ (1 + ω) * m := by
    have hterm : ∀ i, Integrable (fun g ↦ gaussianTail ((b - ℓ i g / b - cos θ * ⟪u i, g⟫) /
        sin θ)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦
      integrable_of_abs_le_of_measurable (continuous_gaussianTail.measurable.comp
        (((measurable_const.sub ((hℓm i).div_const b)).sub (measurable_const.mul
          (by fun_prop : Continuous fun g : EuclideanSpace ℝ (Fin n) ↦
            ⟪u i, g⟫).measurable)).div_const _)) fun g ↦ abs_gaussianTail_le_one _
    rw [hΛ, integral_finsetSum _ fun i _ ↦ hterm i]
    have hi : ∀ i, ∫ g, gaussianTail ((b - ℓ i g / b - cos θ * ⟪u i, g⟫) / sin θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * gaussianTail b *
          ∫ x, exp (ℓ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := fun i ↦ by
      rw [integral_gaussianTail_sub_inner_div (β := fun x ↦ b - ℓ i x / b) (hu i)
        (measurable_const.sub ((hℓm i).div_const b)) (fun x τ ↦ by simp only [hinv i]) hc2 hcs,
        ← integral_const_mul]
      exact integral_mono (integrable_of_abs_le_of_measurable
        (continuous_gaussianTail.measurable.comp
        (measurable_const.sub ((hℓm i).div_const b))) fun g ↦ abs_gaussianTail_le_one _)
        ((hexpi i).const_mul _) fun x ↦ gaussianTail_sub_div_le hb0 hYb2 hYb (hY i x)
    calc ∑ i, ∫ g, gaussianTail ((b - ℓ i g / b - cos θ * ⟪u i, g⟫) / sin θ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ≤ ∑ i, (b⁻¹ + 1) / (1 - Y₀ * b⁻¹ ^ 2) * gaussianTail b *
          ∫ x, exp (ℓ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (1 + ω) * m := by
          rw [← Finset.mul_sum, hω, hm, hk]
          ring
  have hω0 : 0 ≤ ω := by
    rw [hω, sub_nonneg, le_div_iff₀ (by linarith), one_mul]
    have : 0 ≤ Y₀ * b⁻¹ ^ 2 := mul_nonneg hY₀ (sq_nonneg _)
    have : 0 < b⁻¹ := inv_pos.2 hb0
    linarith
  have hexpY : ∀ i, ∫ x, exp (ℓ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ exp Y₀ :=
    fun i ↦ by
      have := integral_mono (hexpi i) (integrable_const (exp Y₀))
        (fun x ↦ exp_le_exp.2 ((le_abs_self _).trans (hY i x)))
      simpa using this
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦
    (exp_pos _).le) hk0.le
  have hmY : m ≤ exp Y₀ := by
    rw [hm, div_le_iff₀ hk0]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hexpY i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hH := exp_neg_sub_mul_le hm0 hω0
  have hI : exp (-((1 + ω) * m)) ≤ exp (-∫ g, Λ g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    exp_le_exp.2 (by linarith)
  have hJ : ω * m ≤ ω * exp Y₀ := mul_le_mul_of_nonneg_left hmY hω0
  rw [hA]
  linarith

end B0124
