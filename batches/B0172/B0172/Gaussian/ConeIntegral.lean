module

public import B0172.Gaussian.DensityBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem measurable_euclideanSpace_apply (i : Fin 3) :
    Measurable fun s : EuclideanSpace ℝ (Fin 3) ↦ s i := by
  fun_prop

theorem lintegral_cone_le {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (c : ℝ) :
    ∫⁻ s, ENNReal.ofReal
      (if 0 ≤ s 0 ∧ β₁ * s 1 ≤ s 0 ∧ c * s 1 + β₂ * s 2 ≤ s 0 then
        max (s 0 + β₁ * s 1 + (c * s 1 + β₂ * s 2)) 0 else 0)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) ≤
      ENNReal.ofReal (9 / ((√(2 * π)) ^ 3 * (β₁ * β₂))) := by
  set K : ℝ := ((√(2 * π)) ^ 3)⁻¹ with hK
  have hK0 : 0 < K := by positivity
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    continuous_gaussianDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (lintegral_euclideanSpace_three_le _).trans ?_
  set κ₁ : ℝ → ℝ → ℝ := fun s₀ s₁ ↦
    if 0 ≤ s₀ ∧ β₁ * s₁ ≤ s₀ then K * exp (-s₀ ^ 2 / 2) else 0 with hκ₁
  have hκ₁0 : ∀ s₀ s₁, 0 ≤ κ₁ s₀ s₁ := fun s₀ s₁ ↦ by
    simp only [hκ₁]
    split_ifs
    · positivity
    · exact le_rfl
  set κ₀ : ℝ → ℝ := fun s₀ ↦
    (if 0 ≤ s₀ then K * exp (-s₀ ^ 2 / 2) else 0) / ((((0 : ℕ) : ℝ) + 2) * β₂) with hκ₀
  have hκ₀0 : ∀ s₀, 0 ≤ κ₀ s₀ := fun s₀ ↦ by
    simp only [hκ₀]
    split_ifs
    · positivity
    · simp
  have hin : ∀ s₀ s₁, ∫⁻ s₂, ((fun x ↦ ENNReal.ofReal (gaussianDensity 3 x)) *
      fun s : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal
        (if 0 ≤ s 0 ∧ β₁ * s 1 ≤ s 0 ∧ c * s 1 + β₂ * s 2 ≤ s 0 then
          max (s 0 + β₁ * s 1 + (c * s 1 + β₂ * s 2)) 0 else 0))
        (WithLp.toLp 2 ![s₀, s₁, s₂]) ≤
      ENNReal.ofReal (κ₁ s₀ s₁ * max (s₀ + β₁ * s₁ + s₀) 0 ^ (0 + 2) /
        ((((0 : ℕ) : ℝ) + 2) * β₂)) := by
    intro s₀ s₁
    refine (lintegral_mono fun s₂ ↦ ?_).trans
      (le_of_eq (lintegral_ite_mul_max_pow hβ₂ (hκ₁0 s₀ s₁) (c * s₁) (s₀ + β₁ * s₁) s₀ 0))
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianDensity_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := gaussianDensity_three_le (WithLp.toLp 2 ![s₀, s₁, s₂])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd ⊢
    by_cases h : 0 ≤ s₀ ∧ β₁ * s₁ ≤ s₀ ∧ c * s₁ + β₂ * s₂ ≤ s₀
    · rw [ite_eq_left h, ite_eq_left h.2.2, pow_one]
      have hk : κ₁ s₀ s₁ = K * exp (-s₀ ^ 2 / 2) := by
        simp only [hκ₁]
        rw [ite_eq_left ⟨h.1, h.2.1⟩]
      rw [hk]
      exact mul_le_mul_of_nonneg_right hd (le_max_right _ _)
    · rw [ite_eq_right h, mul_zero]
      split_ifs
      · exact mul_nonneg (hκ₁0 s₀ s₁) (pow_nonneg (le_max_right _ _) _)
      · exact le_rfl
  have hconv : ∀ s₀ s₁, ENNReal.ofReal (κ₁ s₀ s₁ * max (s₀ + β₁ * s₁ + s₀) 0 ^ (0 + 2) /
        ((((0 : ℕ) : ℝ) + 2) * β₂)) =
      ENNReal.ofReal (if 0 + β₁ * s₁ ≤ s₀ then
        κ₀ s₀ * max (2 * s₀ + (0 + β₁ * s₁)) 0 ^ (1 + 1) else 0) := by
    intro s₀ s₁
    congr 1
    simp only [hκ₁, hκ₀]
    rw [show s₀ + β₁ * s₁ + s₀ = 2 * s₀ + (0 + β₁ * s₁) by ring]
    by_cases h1 : 0 ≤ s₀ ∧ β₁ * s₁ ≤ s₀
    · rw [ite_eq_left h1, ite_eq_left (by linarith [h1.2]), ite_eq_left h1.1]
      ring
    · rw [ite_eq_right h1, zero_mul, zero_div]
      by_cases h2 : 0 + β₁ * s₁ ≤ s₀
      · have h3 : ¬ 0 ≤ s₀ := fun h ↦ h1 ⟨h, by linarith⟩
        rw [ite_eq_left h2, ite_eq_right h3]
        simp
      · rw [ite_eq_right h2]
  have hmid : ∀ s₀, ∫⁻ s₁, ENNReal.ofReal (if 0 + β₁ * s₁ ≤ s₀ then
        κ₀ s₀ * max (2 * s₀ + (0 + β₁ * s₁)) 0 ^ (1 + 1) else 0) =
      ENNReal.ofReal (κ₀ s₀ * max (2 * s₀ + s₀) 0 ^ (1 + 2) / ((((1 : ℕ) : ℝ) + 2) * β₁)) :=
    fun s₀ ↦ lintegral_ite_mul_max_pow hβ₁ (hκ₀0 s₀) 0 (2 * s₀) s₀ 1
  refine (lintegral_mono fun s₀ ↦ (lintegral_mono fun s₁ ↦ (hin s₀ s₁).trans
    (hconv s₀ s₁).le).trans (le_of_eq (hmid s₀))).trans ?_
  have hpt : ∀ s₀ : ℝ, ENNReal.ofReal
      (κ₀ s₀ * max (2 * s₀ + s₀) 0 ^ (1 + 2) / ((((1 : ℕ) : ℝ) + 2) * β₁)) =
      ENNReal.ofReal (9 * K / (2 * (β₁ * β₂))) *
        ENNReal.ofReal (max s₀ 0 ^ 3 * exp (-s₀ ^ 2 / 2)) := by
    intro s₀
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hκ₀]
    split_ifs with h
    · rw [max_eq_left (show (0 : ℝ) ≤ 2 * s₀ + s₀ by linarith), max_eq_left h]
      push_cast
      field_simp
      ring
    · rw [max_eq_right (show 2 * s₀ + s₀ ≤ 0 by linarith), max_eq_right (show s₀ ≤ 0 by linarith)]
      simp
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_max_pow_three_mul_exp,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [hK]
  field_simp

theorem integral_cone_le {e f g : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hg : ‖g‖ = 1) (hef : ⟪e, f⟫ = 0) (heg : ⟪e, g⟫ = 0) (hfg : ⟪f, g⟫ = 0)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (c : ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A)
    (hAx : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A →
      0 ≤ ⟪e, x⟫ ∧ β₁ * ⟪f, x⟫ ≤ ⟪e, x⟫ ∧ c * ⟪f, x⟫ + β₂ * ⟪g, x⟫ ≤ ⟪e, x⟫) :
    ∫ x in A, (⟪e, x⟫ + β₁ * ⟪f, x⟫ + (c * ⟪f, x⟫ + β₂ * ⟪g, x⟫))
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 9 / ((√(2 * π)) ^ 3 * (β₁ * β₂)) := by
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, f, g] i)) with hP
  have hmap := map_stdGaussian_orthonormal_three he hf hg hef heg hfg
  set Ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun s ↦
    if 0 ≤ s 0 ∧ β₁ * s 1 ≤ s 0 ∧ c * s 1 + β₂ * s 2 ≤ s 0 then
      max (s 0 + β₁ * s 1 + (c * s 1 + β₂ * s 2)) 0 else 0 with hΨ
  have h0 := measurable_euclideanSpace_apply 0
  have h1 := measurable_euclideanSpace_apply 1
  have h2 := measurable_euclideanSpace_apply 2
  have hΨm : Measurable Ψ := by
    rw [hΨ]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le measurable_const h0).inter
        ((measurableSet_le (h1.const_mul β₁) h0).inter
          (measurableSet_le ((h1.const_mul c).add (h2.const_mul β₂)) h0))
    · exact ((h0.add (h1.const_mul β₁)).add ((h1.const_mul c).add (h2.const_mul β₂))).max
        measurable_const
  have hΨ0 : ∀ s, 0 ≤ Ψ s := fun s ↦ by
    simp only [hΨ]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hPx : ∀ x, P x 0 = ⟪e, x⟫ ∧ P x 1 = ⟪f, x⟫ ∧ P x 2 = ⟪g, x⟫ := fun x ↦ by
    simp [hP]
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ⟪e, x⟫ + β₁ * ⟪f, x⟫ + (c * ⟪f, x⟫ + β₂ * ⟪g, x⟫) with hφ
  have hφi : Integrable φ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((integrable_inner_stdGaussian e).add ((integrable_inner_stdGaussian f).const_mul β₁)).add
      (((integrable_inner_stdGaussian f).const_mul c).add
        ((integrable_inner_stdGaussian g).const_mul β₂))
  have hψ : ∀ x, Ψ (P x) = if 0 ≤ ⟪e, x⟫ ∧ β₁ * ⟪f, x⟫ ≤ ⟪e, x⟫ ∧
      c * ⟪f, x⟫ + β₂ * ⟪g, x⟫ ≤ ⟪e, x⟫ then max (φ x) 0 else 0 := fun x ↦ by
    obtain ⟨p0, p1, p2⟩ := hPx x
    simp only [hΨ, hφ, p0, p1, p2]
  have hψm : Measurable fun x ↦ Ψ (P x) := hΨm.comp P.continuous.measurable
  have hψi : Integrable (fun x ↦ Ψ (P x)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine hφi.abs.mono' hψm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΨ0 _), hψ]
    split_ifs
    · exact max_le (le_abs_self _) (abs_nonneg _)
    · exact abs_nonneg _
  have hle1 : ∫ x in A, φ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x in A, Ψ (P x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    refine setIntegral_mono_on_ae hφi.integrableOn hψi.integrableOn hA ?_
    filter_upwards [hAx] with x hx hxA
    rw [hψ, ite_eq_left (hx hxA)]
    exact le_max_left _ _
  have hle2 : ∫ x in A, Ψ (P x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x, Ψ (P x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    setIntegral_le_integral hψi (ae_of_all _ fun x ↦ hΨ0 _)
  have heq : ∫ x, Ψ (P x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ s, Ψ s ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [← hmap, integral_map P.continuous.aemeasurable hΨm.aestronglyMeasurable]
  have hle3 : ∫ s, Ψ s ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) ≤
      9 / ((√(2 * π)) ^ 3 * (β₁ * β₂)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΨ0) hΨm.aestronglyMeasurable]
    have h := lintegral_cone_le hβ₁ hβ₂ c
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  exact hle1.trans (hle2.trans (heq.le.trans hle3))

end B0172
