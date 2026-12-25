module

public import B0124.Simplex.Product
public import B0124.Simplex.GammaIntegral

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem integral_eq_inv_mul_integral_comp (H : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ y, H y = b⁻¹ * ∫ t, H (b + t / b) := by
  have h1 := Measure.integral_comp_mul_left (fun y ↦ H (b + y)) b⁻¹
  rw [integral_add_left_eq_self (μ := volume) H b, inv_inv, abs_of_pos hb, smul_eq_mul] at h1
  have h2 : ∫ t, H (b + t / b) = ∫ x, H (b + b⁻¹ * x) := by
    congr 1
    ext t
    rw [div_eq_inv_mul]
  rw [h2, h1]
  field_simp

theorem phi_mul_phi_affine_eq {ρ b s t : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (hb : 0 < b) :
    phi (b + s / b) * (phi ((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)) =
      phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-(1 / (1 + ρ) * (s + t)) -
          (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) := by
  have hρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hρ.le
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hρ0 : 1 - ρ ^ 2 ≠ 0 := hρ.ne'
  set r := (√(2 * π))⁻¹
  have e : exp (-(b + s / b) ^ 2 / 2) *
      exp (-((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) ^ 2 / 2) =
      exp (-b ^ 2 / 2) ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) *
        exp (-(1 / (1 + ρ) * (s + t)) -
          (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) := by
    rw [sq (exp _)]
    simp only [← exp_add]
    congr 1
    rw [div_pow, hσ2]
    field_simp
    ring
  unfold phi
  calc r * exp (-(b + s / b) ^ 2 / 2) *
        (r * exp (-((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) ^ 2 / 2) / √(1 - ρ ^ 2)) =
        r ^ 2 / √(1 - ρ ^ 2) * (exp (-(b + s / b) ^ 2 / 2) *
          exp (-((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) ^ 2 / 2)) := by ring
    _ = _ := by
        rw [e]
        ring

theorem mul_integral_restricted_eq {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {b : ℝ} (hb : 0 < b)
    (k n : ℕ) :
    (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b ^ 2)) *
      ∫ g, ∫ h, (Ici (b / 2)).indicator (1 : ℝ → ℝ) g *
        ((Ici (b / 2)).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ∫ s, ∫ t, (k * phi b / b) ^ 2 * exp (-(1 / (1 + ρ) * (s + t)) -
          (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) *
        ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
          ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
            bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ n)) := by
  have hρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hρ
  have h1 : ∀ g, ∫ h, (Ici (b / 2)).indicator (1 : ℝ → ℝ) g *
      ((Ici (b / 2)).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
        bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n) ∂gaussianReal 0 1 =
      (Ici (b / 2)).indicator (1 : ℝ → ℝ) g * ∫ y, phi ((y - ρ * g) / √(1 - ρ ^ 2)) /
        √(1 - ρ ^ 2) * ((Ici (b / 2)).indicator (1 : ℝ → ℝ) y *
          bivariateNormalLowerOrthant ρ g y ^ n) := fun g ↦ by
    rw [integral_const_mul, integral_comp_affine_gaussianReal
      (fun y ↦ (Ici (b / 2)).indicator (1 : ℝ → ℝ) y * bivariateNormalLowerOrthant ρ g y ^ n) hσ0]
  simp only [h1]
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have h2 : ∀ x, ∫ y, phi ((y - ρ * x) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) *
      ((Ici (b / 2)).indicator (1 : ℝ → ℝ) y * bivariateNormalLowerOrthant ρ x y ^ n) =
      b⁻¹ * ∫ t, phi ((b + t / b - ρ * x) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) *
        ((Ici (b / 2)).indicator (1 : ℝ → ℝ) (b + t / b) *
          bivariateNormalLowerOrthant ρ x (b + t / b) ^ n) := fun x ↦
    integral_eq_inv_mul_integral_comp (fun y ↦ phi ((y - ρ * x) / √(1 - ρ ^ 2)) /
      √(1 - ρ ^ 2) * ((Ici (b / 2)).indicator (1 : ℝ → ℝ) y *
        bivariateNormalLowerOrthant ρ x y ^ n)) hb
  simp only [h2]
  rw [integral_eq_inv_mul_integral_comp _ hb, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  have hφψ : ∀ t, phi (b + s / b) * (phi ((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) /
      √(1 - ρ ^ 2)) = phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-(1 / (1 + ρ) * (s + t)) -
          (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) := fun t ↦
    phi_mul_phi_affine_eq hρ1 hρ2 hb
  have hI : ∀ u : ℝ, (Ici (b / 2)).indicator (1 : ℝ → ℝ) (b + u / b) =
      (Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) u := fun u ↦ by
    refine indicator_one_eq_of_iff ?_
    simp only [mem_Ici]
    constructor
    · intro h
      have : b / 2 - b ≤ u / b := by linarith
      rw [le_div_iff₀ hb] at this
      nlinarith
    · intro h
      have : -(b ^ 2 / 2) / b ≤ u / b := div_le_div_of_nonneg_right h hb.le
      have e : -(b ^ 2 / 2) / b = -(b / 2) := by field_simp
      linarith
  rw [show ∀ A B C D E : ℝ, A * (B * (C * (D * E))) = A * B * C * D * E from
    fun _ _ _ _ _ ↦ by ring, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have he : exp (ρ / (1 + ρ) * b ^ 2) ≠ 0 := (exp_pos _).ne'
  calc (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b ^ 2)) * b⁻¹ * phi (b + s / b) *
        (Ici (b / 2)).indicator 1 (b + s / b) * b⁻¹ *
        (phi ((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) *
          ((Ici (b / 2)).indicator 1 (b + t / b) *
            bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ n)) =
        (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b ^ 2)) * b⁻¹ * b⁻¹ *
          (phi (b + s / b) * (phi ((b + t / b - ρ * (b + s / b)) / √(1 - ρ ^ 2)) /
            √(1 - ρ ^ 2))) * (Ici (b / 2)).indicator 1 (b + s / b) *
          ((Ici (b / 2)).indicator 1 (b + t / b) *
            bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ n) := by ring
    _ = _ := by
        rw [hφψ, hI, hI, exp_neg]
        field_simp

theorem integral_indicator_Iio_mul_pow_le (c : ℝ) (n : ℕ) :
    ∫ x, (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail x) ^ n ∂gaussianReal 0 1 ≤
      (1 - gaussianTail c) ^ (n + 1) := by
  have hC : 0 ≤ 1 - gaussianTail c := by linarith [gaussianTail_le_one c]
  have hm : Measurable fun x ↦ (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail x) ^ n :=
    (measurable_one.indicator measurableSet_Iio).mul
      ((measurable_const.sub continuous_gaussianTail.measurable).pow_const n)
  calc ∫ x, (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail x) ^ n ∂gaussianReal 0 1 ≤
        ∫ x, (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail c) ^ n ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_of_abs_le hm (C := 1) fun x ↦ ?_)
          (((integrable_const 1).indicator measurableSet_Iio).mul_const _) fun x ↦ ?_
        · rw [abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - gaussianTail x by
            linarith [gaussianTail_le_one x]) n)]
          calc |(Iio c).indicator (1 : ℝ → ℝ) x| * (1 - gaussianTail x) ^ n ≤ 1 * 1 :=
                mul_le_mul (abs_indicator_one_le _ _) (pow_le_one₀ (by
                  linarith [gaussianTail_le_one x]) (by linarith [gaussianTail_nonneg x]))
                  (pow_nonneg (by linarith [gaussianTail_le_one x]) n) zero_le_one
            _ = 1 := one_mul 1
        · by_cases hx : x < c
          · rw [Set.indicator_of_mem (show x ∈ Iio c from hx), Pi.one_apply, one_mul, one_mul]
            exact pow_le_pow_left₀ (by linarith [gaussianTail_le_one x])
              (by linarith [antitone_gaussianTail hx.le]) n
          · simp [Set.indicator_of_notMem (show x ∉ Iio c from hx)]
    _ = (1 - gaussianTail c) ^ (n + 1) := by
        rw [integral_mul_const, integral_indicator_one measurableSet_Iio, gaussianReal_real_Iio]
        ring

theorem one_sub_mul_pow_le {ρ : ℝ} (hρ : ρ ^ 2 < 1) (c x y : ℝ) (n : ℕ) :
    0 ≤ (1 - (Ici c).indicator (1 : ℝ → ℝ) x * (Ici c).indicator (1 : ℝ → ℝ) y) *
        bivariateNormalLowerOrthant ρ x y ^ n ∧
      (1 - (Ici c).indicator (1 : ℝ → ℝ) x * (Ici c).indicator (1 : ℝ → ℝ) y) *
        bivariateNormalLowerOrthant ρ x y ^ n ≤
      (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail x) ^ n +
        (Iio c).indicator (1 : ℝ → ℝ) y * (1 - gaussianTail y) ^ n := by
  have hJ0 := bivariateNormalLowerOrthant_nonneg ρ x y
  have hJx := bivariateNormalLowerOrthant_le_left ρ x y
  have hJy := bivariateNormalLowerOrthant_le_right hρ x y
  have hpx : 0 ≤ (1 - gaussianTail x) ^ n := pow_nonneg (by linarith [gaussianTail_le_one x]) n
  have hpy : 0 ≤ (1 - gaussianTail y) ^ n := pow_nonneg (by linarith [gaussianTail_le_one y]) n
  have hJn0 : 0 ≤ bivariateNormalLowerOrthant ρ x y ^ n := pow_nonneg hJ0 n
  by_cases hx : c ≤ x
  · by_cases hy : c ≤ y
    · rw [Set.indicator_of_mem (show x ∈ Ici c from hx),
        Set.indicator_of_mem (show y ∈ Ici c from hy),
        Set.indicator_of_notMem (show x ∉ Iio c from not_lt.2 hx),
        Set.indicator_of_notMem (show y ∉ Iio c from not_lt.2 hy)]
      simp
    · rw [Set.indicator_of_notMem (show y ∉ Ici c from hy),
        Set.indicator_of_mem (show y ∈ Iio c from lt_of_not_ge hy),
        Set.indicator_of_notMem (show x ∉ Iio c from not_lt.2 hx)]
      simp only [mul_zero, sub_zero, one_mul, Pi.one_apply, zero_mul, zero_add]
      exact ⟨hJn0, pow_le_pow_left₀ hJ0 hJy n⟩
  · rw [Set.indicator_of_notMem (show x ∉ Ici c from hx),
      Set.indicator_of_mem (show x ∈ Iio c from lt_of_not_ge hx)]
    simp only [zero_mul, sub_zero, one_mul, Pi.one_apply]
    refine ⟨hJn0, (pow_le_pow_left₀ hJ0 hJx n).trans ?_⟩
    have : 0 ≤ (Iio c).indicator (1 : ℝ → ℝ) y * (1 - gaussianTail y) ^ n :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hpy
    linarith

theorem integral_integral_mono_of_abs_le {F G : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hFC : ∀ x y, |F x y| ≤ C) (hGC : ∀ x y, |G x y| ≤ C) (h : ∀ x y, F x y ≤ G x y) :
    ∫ x, ∫ y, F x y ∂gaussianReal 0 1 ∂gaussianReal 0 1 ≤
      ∫ x, ∫ y, G x y ∂gaussianReal 0 1 ∂gaussianReal 0 1 :=
  integral_mono (integrable_integral_of_abs_le hF hFC) (integrable_integral_of_abs_le hG hGC)
    fun x ↦ integral_mono (integrable_of_abs_le (hF.comp (measurable_const.prodMk measurable_id))
      (hFC x)) (integrable_of_abs_le (hG.comp (measurable_const.prodMk measurable_id)) (hGC x))
        (h x)

theorem integral_integral_sub_of_abs_le {F G : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hFC : ∀ x y, |F x y| ≤ C) (hGC : ∀ x y, |G x y| ≤ C) :
    ∫ x, ∫ y, F x y ∂gaussianReal 0 1 ∂gaussianReal 0 1 -
        ∫ x, ∫ y, G x y ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ∫ x, ∫ y, (F x y - G x y) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  rw [← integral_sub (integrable_integral_of_abs_le hF hFC)
    (integrable_integral_of_abs_le hG hGC)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (integral_sub (integrable_of_abs_le (hF.comp (measurable_const.prodMk measurable_id))
    (hFC x)) (integrable_of_abs_le (hG.comp (measurable_const.prodMk measurable_id))
      (hGC x))).symm

theorem integral_sub_integral_restricted_bounds {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (c : ℝ)
    (n : ℕ) :
    0 ≤ ∫ g, ∫ h, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 -
      ∫ g, ∫ h, (Ici c).indicator (1 : ℝ → ℝ) g *
        ((Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∧
    ∫ g, ∫ h, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 -
      ∫ g, ∫ h, (Ici c).indicator (1 : ℝ → ℝ) g *
        ((Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 ≤ 2 * (1 - gaussianTail c) ^ (n + 1) := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hy : Measurable fun q : ℝ × ℝ ↦ ρ * q.1 + √(1 - ρ ^ 2) * q.2 :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hJm : Measurable (Function.uncurry fun g h : ℝ ↦
      bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n) :=
    ((measurable_bivariateNormalLowerOrthant ρ).comp (measurable_fst.prodMk hy)).pow_const n
  have hJb : ∀ x y : ℝ, |bivariateNormalLowerOrthant ρ x y ^ n| ≤ 1 := fun x y ↦ by
    rw [abs_of_nonneg (pow_nonneg (bivariateNormalLowerOrthant_nonneg _ _ _) n)]
    exact pow_le_one₀ (bivariateNormalLowerOrthant_nonneg _ _ _)
      (bivariateNormalLowerOrthant_le_one _ _ _)
  have hAm : Measurable ((Ici c).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Ici
  have hF2 : Measurable (Function.uncurry fun g h : ℝ ↦ (Ici c).indicator (1 : ℝ → ℝ) g *
      ((Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
        bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)) :=
    (hAm.comp measurable_fst).mul ((hAm.comp hy).mul hJm)
  have hF2b : ∀ g h : ℝ, |(Ici c).indicator (1 : ℝ → ℝ) g *
      ((Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
        bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)| ≤ 1 := fun g h ↦ by
    rw [abs_mul, abs_mul]
    have h1 := abs_indicator_one_le (Ici c) g
    have h2 := abs_indicator_one_le (Ici c) (ρ * g + √(1 - ρ ^ 2) * h)
    have h3 := hJb g (ρ * g + √(1 - ρ ^ 2) * h)
    calc |(Ici c).indicator (1 : ℝ → ℝ) g| * (|(Ici c).indicator (1 : ℝ → ℝ)
          (ρ * g + √(1 - ρ ^ 2) * h)| *
          |bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n|)
          ≤ 1 * (1 * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 1 := by ring
  rw [integral_integral_sub_of_abs_le hJm hF2 (fun g _ ↦ hJb g _) hF2b]
  have hpt := fun g h : ℝ ↦ one_sub_mul_pow_le hρ c g (ρ * g + √(1 - ρ ^ 2) * h) n
  have hD : Measurable (Function.uncurry fun g h : ℝ ↦
      bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n -
        (Ici c).indicator (1 : ℝ → ℝ) g *
        ((Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)) := hJm.sub hF2
  have hDb : ∀ g h : ℝ, |bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n -
      (Ici c).indicator (1 : ℝ → ℝ) g * ((Ici c).indicator (1 : ℝ → ℝ)
        (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)| ≤
      2 := fun g h ↦ by
    have := abs_sub (bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n)
      ((Ici c).indicator (1 : ℝ → ℝ) g * ((Ici c).indicator (1 : ℝ → ℝ)
        (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n))
    linarith [hJb g (ρ * g + √(1 - ρ ^ 2) * h), hF2b g h]
  have hEq : ∀ g h : ℝ, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n -
      (Ici c).indicator (1 : ℝ → ℝ) g * ((Ici c).indicator (1 : ℝ → ℝ)
        (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n) =
      (1 - (Ici c).indicator (1 : ℝ → ℝ) g *
        (Ici c).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h)) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n := fun g h ↦ by ring
  constructor
  · refine integral_nonneg fun g ↦ integral_nonneg fun h ↦ ?_
    rw [hEq]
    exact (hpt g h).1
  · set f : ℝ → ℝ := fun x ↦ (Iio c).indicator (1 : ℝ → ℝ) x * (1 - gaussianTail x) ^ n
      with hf
    have hfm : Measurable f := (measurable_one.indicator measurableSet_Iio).mul
      ((measurable_const.sub continuous_gaussianTail.measurable).pow_const n)
    have hfb : ∀ x, |f x| ≤ 1 := fun x ↦ by
      rw [hf, abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - gaussianTail x by
        linarith [gaussianTail_le_one x]) n)]
      calc |(Iio c).indicator (1 : ℝ → ℝ) x| * (1 - gaussianTail x) ^ n ≤ 1 * 1 :=
            mul_le_mul (abs_indicator_one_le _ _) (pow_le_one₀ (by
              linarith [gaussianTail_le_one x]) (by linarith [gaussianTail_nonneg x]))
              (pow_nonneg (by linarith [gaussianTail_le_one x]) n) zero_le_one
        _ = 1 := one_mul 1
    have hS : Measurable (Function.uncurry fun g h : ℝ ↦
        f g + f (ρ * g + √(1 - ρ ^ 2) * h)) := (hfm.comp measurable_fst).add (hfm.comp hy)
    have hSb : ∀ g h : ℝ, |f g + f (ρ * g + √(1 - ρ ^ 2) * h)| ≤ 2 := fun g h ↦ by
      have := abs_add_le (f g) (f (ρ * g + √(1 - ρ ^ 2) * h))
      linarith [hfb g, hfb (ρ * g + √(1 - ρ ^ 2) * h)]
    have hle := integral_integral_mono_of_abs_le hD hS hDb hSb fun g h ↦ by
      rw [hEq]
      exact (hpt g h).2
    have hsplit : ∫ g, ∫ h, (f g + f (ρ * g + √(1 - ρ ^ 2) * h)) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 = ∫ g, f g ∂gaussianReal 0 1 + ∫ t, f t ∂gaussianReal 0 1 := by
      have h1 : ∀ g, ∫ h, (f g + f (ρ * g + √(1 - ρ ^ 2) * h)) ∂gaussianReal 0 1 =
          f g + ∫ h, f (ρ * g + √(1 - ρ ^ 2) * h) ∂gaussianReal 0 1 := fun g ↦ by
        have hi : Integrable (fun h ↦ f (ρ * g + √(1 - ρ ^ 2) * h)) (gaussianReal 0 1) :=
          integrable_of_abs_le (hfm.comp ((measurable_const.add
            (measurable_const.mul measurable_id)))) fun _ ↦ hfb _
        rw [integral_add (integrable_const _) hi]
        simp
      simp only [h1]
      rw [integral_add (integrable_of_abs_le hfm hfb) (integrable_integral_of_abs_le
        (F := fun g h ↦ f (ρ * g + √(1 - ρ ^ 2) * h)) (hfm.comp hy) fun _ _ ↦ hfb _),
        integral_integral_add_eq hfm hfb, sqrt_sq_add_one_sub_sq hρ]
      simp
    have hb := integral_indicator_Iio_mul_pow_le c n
    rw [hsplit] at hle
    linarith

end B0124
