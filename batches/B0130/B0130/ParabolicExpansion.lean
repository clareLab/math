module

public import B0130.ParabolicDeficit

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Interval
open B0070

attribute [local fun_prop] continuous_normalCdf continuous_phi

theorem integrable_parabolic_sq (t c : ℝ) :
    Integrable (fun y : ℝ ↦ (t * (y ^ 2 - 1) + c) ^ 2) (gaussianReal 0 1) :=
  (integrable_even_poly_gaussianReal ((c - t) ^ 2) (2 * (c - t) * t) (t ^ 2) 0 0).congr
    (ae_of_all _ fun y ↦ by ring)

theorem integrable_parabolic_pow_four (t c : ℝ) :
    Integrable (fun y : ℝ ↦ (t * (y ^ 2 - 1) + c) ^ 4) (gaussianReal 0 1) :=
  (integrable_even_poly_gaussianReal ((c - t) ^ 4) (4 * (c - t) ^ 3 * t) (6 * (c - t) ^ 2 * t ^ 2)
    (4 * (c - t) * t ^ 3) (t ^ 4)).congr (ae_of_all _ fun y ↦ by ring)

theorem integral_parabolic_sq (t c : ℝ) :
    ∫ y, (t * (y ^ 2 - 1) + c) ^ 2 ∂gaussianReal 0 1 = 2 * t ^ 2 + c ^ 2 := by
  have e : (fun y : ℝ ↦ (t * (y ^ 2 - 1) + c) ^ 2) = fun y ↦
      (c - t) ^ 2 + 2 * (c - t) * t * y ^ 2 + t ^ 2 * y ^ 4 + 0 * y ^ 6 + 0 * y ^ 8 := by
    funext y
    ring
  rw [e, integral_even_poly_gaussianReal]
  ring

theorem integral_parabolic_pow_four_le (t c : ℝ) :
    ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1 ≤ 8 * (60 * t ^ 4 + c ^ 4) := by
  have hB : Integrable (fun y : ℝ ↦ 8 * (t ^ 4 * (y ^ 2 - 1) ^ 4 + c ^ 4)) (gaussianReal 0 1) :=
    (integrable_even_poly_gaussianReal (8 * (t ^ 4 + c ^ 4)) (-32 * t ^ 4) (48 * t ^ 4)
      (-32 * t ^ 4) (8 * t ^ 4)).congr (ae_of_all _ fun y ↦ by ring)
  calc ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1 ≤
        ∫ y, 8 * (t ^ 4 * (y ^ 2 - 1) ^ 4 + c ^ 4) ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_parabolic_pow_four t c) hB fun y ↦ ?_
        have hp : 0 ≤ 7 * (t * (y ^ 2 - 1)) ^ 2 + 10 * (t * (y ^ 2 - 1)) * c + 7 * c ^ 2 := by
          nlinarith [sq_nonneg (t * (y ^ 2 - 1) + c), sq_nonneg (t * (y ^ 2 - 1)), sq_nonneg c]
        have h := mul_nonneg (sq_nonneg (t * (y ^ 2 - 1) - c)) hp
        have e : t ^ 4 * (y ^ 2 - 1) ^ 4 = (t * (y ^ 2 - 1)) ^ 4 := by ring
        show (t * (y ^ 2 - 1) + c) ^ 4 ≤ 8 * (t ^ 4 * (y ^ 2 - 1) ^ 4 + c ^ 4)
        rw [e]
        nlinarith [h]
    _ = 8 * (60 * t ^ 4 + c ^ 4) := by
        have e : (fun y : ℝ ↦ 8 * (t ^ 4 * (y ^ 2 - 1) ^ 4 + c ^ 4)) = fun y ↦
            8 * (t ^ 4 + c ^ 4) + -32 * t ^ 4 * y ^ 2 + 48 * t ^ 4 * y ^ 4 + -32 * t ^ 4 * y ^ 6 +
              8 * t ^ 4 * y ^ 8 := by
          funext y
          ring
        rw [e, integral_even_poly_gaussianReal]
        ring

theorem abs_normalCdf_mul_phi_sub_le {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    |(normalCdf (κ * x) - 1 / 2) * phi x - phi 0 ^ 2 * κ * x| ≤
      phi 0 ^ 2 * (κ ^ 3 / 6 + κ / 2) * |x| ^ 3 := by
  have hφx := phi_nonneg x
  have hφle := phi_le x
  have hφ0 := phi_pos 0
  have hA := abs_normalCdf_sub_le (κ * x)
  have hD := abs_phi_sub_phi_zero_le x
  have e : (normalCdf (κ * x) - 1 / 2) * phi x - phi 0 ^ 2 * κ * x =
      (normalCdf (κ * x) - 1 / 2 - phi 0 * (κ * x)) * phi x +
        phi 0 * κ * x * (phi x - phi 0) := by ring
  rw [e]
  have hAφ : |(normalCdf (κ * x) - 1 / 2 - phi 0 * (κ * x)) * phi x| ≤
      phi 0 * |κ * x| ^ 3 / 6 * phi 0 := by
    rw [abs_mul, abs_of_nonneg hφx]
    exact mul_le_mul hA hφle hφx ((abs_nonneg _).trans hA)
  have hB : |phi 0 * κ * x * (phi x - phi 0)| ≤ phi 0 * κ * |x| * (phi 0 * (x ^ 2 / 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0.le, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg hφ0.le hκ) (abs_nonneg x))
  calc _ ≤ |(normalCdf (κ * x) - 1 / 2 - phi 0 * (κ * x)) * phi x| +
        |phi 0 * κ * x * (phi x - phi 0)| := abs_add_le _ _
    _ ≤ phi 0 * |κ * x| ^ 3 / 6 * phi 0 + phi 0 * κ * |x| * (phi 0 * (x ^ 2 / 2)) :=
        add_le_add hAφ hB
    _ = phi 0 ^ 2 * (κ ^ 3 / 6 + κ / 2) * |x| ^ 3 := by
        rw [abs_mul, abs_of_nonneg hκ, ← sq_abs x]
        ring

theorem abs_integral_normalCdf_mul_phi_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (k : ℝ) :
    |(∫ x in (0 : ℝ)..k, normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) -
        phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * k ^ 2 - (normalCdf k - 1 / 2) / 2| ≤
      phi 0 ^ 2 * ((ρ / √(1 - ρ ^ 2)) ^ 3 / 6 + ρ / √(1 - ρ ^ 2) / 2) * k ^ 4 := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ / √(1 - ρ ^ 2) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg hρ0 (Real.sqrt_nonneg _)
  have e1 : ∀ x : ℝ, (ρ * x - 0) / √(1 - ρ ^ 2) = κ * x := fun x ↦ by
    rw [hκ]
    ring
  simp_rw [e1, ← hκ]
  have hc1 : Continuous fun x ↦ normalCdf (κ * x) * phi x := by fun_prop
  have e : (∫ x in (0 : ℝ)..k, normalCdf (κ * x) * phi x) - phi 0 ^ 2 * κ / 2 * k ^ 2 -
      (normalCdf k - 1 / 2) / 2 =
      ∫ x in (0 : ℝ)..k, ((normalCdf (κ * x) - 1 / 2) * phi x - phi 0 ^ 2 * κ * x) := by
    have hc3 : Continuous fun x ↦ 1 / 2 * phi x := by fun_prop
    have hc4 : Continuous fun x : ℝ ↦ phi 0 ^ 2 * κ * x := by fun_prop
    have hc2 : Continuous fun x ↦ 1 / 2 * phi x + phi 0 ^ 2 * κ * x := hc3.add hc4
    have e2 : (fun x ↦ (normalCdf (κ * x) - 1 / 2) * phi x - phi 0 ^ 2 * κ * x) =
        fun x ↦ normalCdf (κ * x) * phi x - (1 / 2 * phi x + phi 0 ^ 2 * κ * x) := by
      funext x
      ring
    rw [e2, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 k) (hc2.intervalIntegrable 0 k),
      intervalIntegral.integral_add (hc3.intervalIntegrable 0 k) (hc4.intervalIntegrable 0 k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      normalCdf_eq k]
    ring
  rw [e]
  have hM : 0 ≤ phi 0 ^ 2 * (κ ^ 3 / 6 + κ / 2) :=
    mul_nonneg (sq_nonneg _) (by have := pow_nonneg hκ0 3; linarith)
  have hb : ∀ x ∈ Ι (0 : ℝ) k, ‖(normalCdf (κ * x) - 1 / 2) * phi x - phi 0 ^ 2 * κ * x‖ ≤
      phi 0 ^ 2 * (κ ^ 3 / 6 + κ / 2) * |k| ^ 3 := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (abs_normalCdf_mul_phi_sub_le hκ0 x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) (abs_le_of_mem_uIoc hx) 3) hM)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero] at h
  have hk4 : |k| ^ 3 * |k| = k ^ 4 := by
    calc |k| ^ 3 * |k| = (|k| ^ 2) ^ 2 := by ring
      _ = (k ^ 2) ^ 2 := by rw [sq_abs]
      _ = k ^ 4 := by ring
  rw [mul_assoc, hk4] at h
  exact h

theorem integral_indicator_sub_mul_normalCdf {ρ : ℝ} (k : ℝ) :
    ∫ x in (0 : ℝ)..k, normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x =
      ∫ x, ((Ici 0).indicator 1 x - (Ici k).indicator 1 x) *
        normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) ∂gaussianReal 0 1 :=
  (integral_indicator_sub_mul_gaussianReal (by fun_prop) (fun x ↦ abs_normalCdf_le_one _) k).symm

theorem abs_integral_normalCdf_mul_phi_le_one (ρ k : ℝ) :
    |∫ x in (0 : ℝ)..k, normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x| ≤ 1 := by
  rw [integral_indicator_sub_mul_normalCdf, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x ↦ ?_)).trans (by simp)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_indicator_sub_indicator_le _ _ x) (abs_normalCdf_le_one _)
    (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem abs_integral_mul_ornsteinUhlenbeck_halfSpace_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) {t c : ℝ}
    (hhalf : ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 = 1 / 2) :
    |∫ y, (∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
        normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) ∂gaussianReal 0 1 -
        phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * (2 * t ^ 2 + c ^ 2)| ≤
      phi 0 ^ 2 * ((ρ / √(1 - ρ ^ 2)) ^ 3 / 6 + ρ / √(1 - ρ ^ 2) / 2) *
        ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1 := by
  have hc : Continuous fun x ↦ normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x := by fun_prop
  have hJc : Continuous fun k ↦
      ∫ x in (0 : ℝ)..k, normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x :=
    intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0
  have hJi : Integrable (fun y : ℝ ↦ ∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
      normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) (gaussianReal 0 1) :=
    integrable_of_abs_le_one ((hJc.comp (by fun_prop : Continuous fun y : ℝ ↦
      t * (y ^ 2 - 1) + c)).aestronglyMeasurable) fun y ↦ abs_integral_normalCdf_mul_phi_le_one _ _
  have h2 : Integrable (fun y : ℝ ↦ phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * (t * (y ^ 2 - 1) + c) ^ 2)
      (gaussianReal 0 1) := (integrable_parabolic_sq t c).const_mul _
  have h3 : Integrable (fun y : ℝ ↦ (normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2) / 2)
      (gaussianReal 0 1) :=
    ((integrable_normalCdf_parabolic t c).sub (integrable_const _)).div_const _
  have h12 : Integrable (fun y : ℝ ↦ (∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
      normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) -
        phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * (t * (y ^ 2 - 1) + c) ^ 2) (gaussianReal 0 1) :=
    hJi.sub h2
  have e : ∫ y, (∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
        normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) ∂gaussianReal 0 1 -
        phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * (2 * t ^ 2 + c ^ 2) =
      ∫ y, ((∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
        normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) -
        phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) / 2 * (t * (y ^ 2 - 1) + c) ^ 2 -
          (normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2) / 2) ∂gaussianReal 0 1 := by
    rw [integral_sub h12 h3, integral_sub hJi h2, integral_const_mul, integral_parabolic_sq,
      integral_div, integral_sub (integrable_normalCdf_parabolic t c) (integrable_const _), hhalf]
    simp
  rw [e, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_parabolic_pow_four t c).const_mul _)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_normalCdf_mul_phi_sub_le hρ0 _)

theorem integrable_parabolic_mul_parabolic {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (t c : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (t * (p.1 ^ 2 - 1) + c) *
      (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (t * (p.1 ^ 2 - 1) + c) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_parabolic_sq t c).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_comp_add_gaussianReal (integrable_parabolic_sq t c) hρ
  refine ((h1.add h2).div_const 2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := two_mul_le_add_sq |t * (p.1 ^ 2 - 1) + c|
    |t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c|
  rw [sq_abs, sq_abs] at this
  change _ ≤ ((t * (p.1 ^ 2 - 1) + c) ^ 2 +
    (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) ^ 2) / 2
  linarith

theorem integral_parabolic_mul_parabolic {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (t c : ℝ) :
    ∫ p, (t * (p.1 ^ 2 - 1) + c) * (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 2 * ρ ^ 2 * t ^ 2 + c ^ 2 := by
  have inner : ∀ y : ℝ, ∫ w, (t * (y ^ 2 - 1) + c) *
      (t * ((ρ * y + √(1 - ρ ^ 2) * w) ^ 2 - 1) + c) ∂gaussianReal 0 1 =
        (t * (y ^ 2 - 1) + c) * (t * ρ ^ 2 * (y ^ 2 - 1) + c) := by
    intro y
    rw [integral_const_mul]
    congr 1
    have e : (fun w : ℝ ↦ t * ((ρ * y + √(1 - ρ ^ 2) * w) ^ 2 - 1) + c) = fun w ↦
        (t * (ρ ^ 2 * y ^ 2 - 1) + c) + (2 * t * ρ * √(1 - ρ ^ 2) * y) * w +
          (t * √(1 - ρ ^ 2) ^ 2) * w ^ 2 := by
      funext w
      ring
    rw [e, integral_linear_quadratic_gaussianReal, Real.sq_sqrt (by linarith)]
    ring
  rw [integral_prod _ (integrable_parabolic_mul_parabolic hρ t c)]
  calc ∫ y, ∫ w, (t * (y ^ 2 - 1) + c) * (t * ((ρ * y + √(1 - ρ ^ 2) * w) ^ 2 - 1) + c)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
        ∫ y, (t * (y ^ 2 - 1) + c) * (t * ρ ^ 2 * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ inner)
    _ = 2 * ρ ^ 2 * t ^ 2 + c ^ 2 := by
        have e : (fun y : ℝ ↦ (t * (y ^ 2 - 1) + c) * (t * ρ ^ 2 * (y ^ 2 - 1) + c)) = fun y ↦
            (c - t) * (c - t * ρ ^ 2) + ((c - t) * (t * ρ ^ 2) + (c - t * ρ ^ 2) * t) * y ^ 2 +
              (t ^ 2 * ρ ^ 2) * y ^ 4 + 0 * y ^ 6 + 0 * y ^ 8 := by
          funext y
          ring
        rw [e, integral_even_poly_gaussianReal]
        ring

theorem integral_parabolic_fst_pow_four (t c : ℝ) :
    ∫ p : ℝ × ℝ, (t * (p.1 ^ 2 - 1) + c) ^ 4 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1 := by
  rw [integral_prod _ ((integrable_parabolic_pow_four t c).comp_fst _)]
  simp

theorem integral_parabolic_comp_add_pow_four {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (t c : ℝ) :
    ∫ p : ℝ × ℝ, (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) ^ 4
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1 := by
  rw [integral_prod _ (integrable_comp_add_gaussianReal (integrable_parabolic_pow_four t c) hρ)]
  exact integral_integral_comp_add_gaussianReal (integrable_parabolic_pow_four t c) hρ

theorem abs_integral_mul_ornsteinUhlenbeck_parabolic_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (t c : ℝ) :
    |∫ p, bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
        (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) -
        phi 0 ^ 2 / √(1 - ρ ^ 2) * (2 * ρ ^ 2 * t ^ 2 + c ^ 2)| ≤
      phi 0 ^ 2 / √(1 - ρ ^ 2) * (∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1) /
        (1 - ρ) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hP : Integrable (fun p : ℝ × ℝ ↦ bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
      (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_of_abs_le_one (((measurable_bivariateNormalRectangle ρ).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (t * (p.1 ^ 2 - 1) + c,
        t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c))).aestronglyMeasurable)
      fun p ↦ abs_bivariateNormalRectangle_le_one _ _ _
  have hH := (integrable_parabolic_mul_parabolic hρ2 t c).const_mul (phi 0 ^ 2 / √(1 - ρ ^ 2))
  have h4a : Integrable (fun p : ℝ × ℝ ↦ (t * (p.1 ^ 2 - 1) + c) ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_parabolic_pow_four t c).comp_fst _
  have h4b : Integrable (fun p : ℝ × ℝ ↦ (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_comp_add_gaussianReal (integrable_parabolic_pow_four t c) hρ2
  have hB : Integrable (fun p : ℝ × ℝ ↦ phi 0 ^ 2 / √(1 - ρ ^ 2) *
      ((t * (p.1 ^ 2 - 1) + c) ^ 4 + (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) ^ 4) /
        (2 * (1 - ρ))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((h4a.add h4b).const_mul _).div_const _
  have e : ∫ p, bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
        (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) -
        phi 0 ^ 2 / √(1 - ρ ^ 2) * (2 * ρ ^ 2 * t ^ 2 + c ^ 2) =
      ∫ p, (bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
        (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c) - phi 0 ^ 2 / √(1 - ρ ^ 2) *
          ((t * (p.1 ^ 2 - 1) + c) * (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c)))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [integral_sub hP hH, integral_const_mul, integral_parabolic_mul_parabolic hρ2]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hB (ae_of_all _ fun p ↦ ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, ← mul_assoc]
    exact abs_bivariateNormalRectangle_sub_le hρ0 hρ1 _ _
  · rw [integral_div, integral_const_mul, integral_add h4a h4b, integral_parabolic_fst_pow_four,
      integral_parabolic_comp_add_pow_four hρ2, mul_comm (2 : ℝ) (1 - ρ), ← div_div]
    ring

theorem abs_pow_three_le {t : ℝ} (ht : 0 < t) (h : ℝ) :
    |h| ^ 3 ≤ (t * h ^ 2 + h ^ 4 / t) / 2 := by
  have ea : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
  have eb : h ^ 4 = |h| ^ 4 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, ea]
    ring
  rw [ea, eb, add_div' _ _ _ ht.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t * |h| - |h| ^ 2), abs_nonneg h]

theorem abs_abs_normalCdf_parabolic_sub_le {t : ℝ} (ht : 0 < t) (c y : ℝ) :
    |(|normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| - phi 0 * t * |y ^ 2 - 1|)| ≤
      phi 0 * |c| + phi 0 / 12 * (t * (t * (y ^ 2 - 1) + c) ^ 2 +
        (t * (y ^ 2 - 1) + c) ^ 4 / t) := by
  have hφ := phi_pos 0
  have h1 : |(|normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| - phi 0 * |t * (y ^ 2 - 1) + c|)| ≤
      phi 0 * |t * (y ^ 2 - 1) + c| ^ 3 / 6 := by
    have := abs_abs_sub_abs_le_abs_sub (normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2)
      (phi 0 * (t * (y ^ 2 - 1) + c))
    rw [abs_mul, abs_of_pos hφ] at this
    exact this.trans (abs_normalCdf_sub_le _)
  have h2 : |(phi 0 * |t * (y ^ 2 - 1) + c| - phi 0 * t * |y ^ 2 - 1|)| ≤ phi 0 * |c| := by
    have := abs_abs_sub_abs_le_abs_sub (t * (y ^ 2 - 1) + c) (t * (y ^ 2 - 1))
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht] at this
    rw [show phi 0 * |t * (y ^ 2 - 1) + c| - phi 0 * t * |y ^ 2 - 1| =
      phi 0 * (|t * (y ^ 2 - 1) + c| - t * |y ^ 2 - 1|) by ring, abs_mul, abs_of_pos hφ]
    exact mul_le_mul_of_nonneg_left this hφ.le
  have h3 := abs_pow_three_le ht (t * (y ^ 2 - 1) + c)
  have h4 : phi 0 * |t * (y ^ 2 - 1) + c| ^ 3 / 6 ≤
      phi 0 / 12 * (t * (t * (y ^ 2 - 1) + c) ^ 2 + (t * (y ^ 2 - 1) + c) ^ 4 / t) := by
    have := mul_le_mul_of_nonneg_left h3 hφ.le
    linarith
  calc _ ≤ |(|normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| - phi 0 * |t * (y ^ 2 - 1) + c|)| +
        |(phi 0 * |t * (y ^ 2 - 1) + c| - phi 0 * t * |y ^ 2 - 1|)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

theorem abs_symmDiff_parabolic_sub_le {t : ℝ} (ht : 0 < t) (c : ℝ) :
    |∫ y, |normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| ∂gaussianReal 0 1 - 4 * phi 0 * phi 1 * t| ≤
      phi 0 * |c| + phi 0 / 12 * (t * (2 * t ^ 2 + c ^ 2) +
        (∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1) / t) := by
  have hi1 : Integrable (fun y : ℝ ↦ |normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2|)
      (gaussianReal 0 1) :=
    ((integrable_normalCdf_parabolic t c).sub (integrable_const _)).abs
  have hg : Integrable (fun y : ℝ ↦ y ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have hi2 : Integrable (fun y : ℝ ↦ phi 0 * t * |y ^ 2 - 1|) (gaussianReal 0 1) :=
    hg.abs.const_mul _
  have hB3 : Integrable (fun y : ℝ ↦ t * (t * (y ^ 2 - 1) + c) ^ 2) (gaussianReal 0 1) :=
    (integrable_parabolic_sq t c).const_mul t
  have hB4 : Integrable (fun y : ℝ ↦ (t * (y ^ 2 - 1) + c) ^ 4 / t) (gaussianReal 0 1) :=
    (integrable_parabolic_pow_four t c).div_const t
  have hB2 : Integrable (fun y : ℝ ↦ phi 0 / 12 * (t * (t * (y ^ 2 - 1) + c) ^ 2 +
      (t * (y ^ 2 - 1) + c) ^ 4 / t)) (gaussianReal 0 1) := (hB3.add hB4).const_mul _
  have hB : Integrable (fun y : ℝ ↦ phi 0 * |c| + phi 0 / 12 * (t * (t * (y ^ 2 - 1) + c) ^ 2 +
      (t * (y ^ 2 - 1) + c) ^ 4 / t)) (gaussianReal 0 1) := (integrable_const _).add hB2
  have e : ∫ y, |normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| ∂gaussianReal 0 1 -
      4 * phi 0 * phi 1 * t = ∫ y, (|normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| -
        phi 0 * t * |y ^ 2 - 1|) ∂gaussianReal 0 1 := by
    rw [integral_sub hi1 hi2, integral_const_mul, integral_abs_sq_sub_one_gaussianReal]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hB (ae_of_all _ fun y ↦ ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact abs_abs_normalCdf_parabolic_sub_le ht c y
  · rw [integral_add (integrable_const _) hB2, integral_const_mul (phi 0 / 12),
      integral_add hB3 hB4, integral_const_mul t, integral_div, integral_parabolic_sq]
    simp

end B0130
