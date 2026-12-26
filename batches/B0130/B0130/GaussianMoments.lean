module

public import B0130.OneDimensional
public import Mathlib.MeasureTheory.Group.Convolution

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open B0070

theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal)
      (ENNReal.natCast_ne_top k)).integrable_norm_pow hk.ne'
    refine h.mono' (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp [norm_pow]

theorem integral_gaussianReal_eq_mul (f : ℝ → ℝ) :
    ∫ y, f y ∂gaussianReal 0 1 = ∫ y, f y * phi y := by
  rw [integral_gaussianReal_eq]
  congr 1
  ext y
  rw [smul_eq_mul, mul_comm]

theorem integral_pow_add_two_mul_phi (k : ℕ) :
    ∫ y, y ^ (k + 2) * phi y = ((k : ℝ) + 1) * ∫ y, y ^ k * phi y := by
  have hu : ∀ y : ℝ, HasDerivAt (fun y ↦ y ^ (k + 1)) (((k : ℝ) + 1) * y ^ k) y := fun y ↦ by
    convert hasDerivAt_pow (k + 1) y using 1
    simp
  have h1 : Integrable ((fun y : ℝ ↦ y ^ (k + 1)) * fun y ↦ -(y * phi y)) :=
    ((integrable_pow_mul_phi (k + 2)).neg).congr (ae_of_all _ fun y ↦ by
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring)
  have h2 : Integrable ((fun y : ℝ ↦ ((k : ℝ) + 1) * y ^ k) * phi) :=
    ((integrable_pow_mul_phi k).const_mul ((k : ℝ) + 1)).congr (ae_of_all _ fun y ↦ by
      simp only [Pi.mul_apply]
      ring)
  have h3 : Integrable ((fun y : ℝ ↦ y ^ (k + 1)) * phi) := integrable_pow_mul_phi (k + 1)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ hu y)
    (fun y _ ↦ hasDerivAt_phi y) h1 h2 h3
  have e1 : ∫ y, y ^ (k + 2) * phi y = -∫ y, y ^ (k + 1) * -(y * phi y) := by
    rw [← integral_neg]
    congr 1
    ext y
    ring
  rw [e1, h, neg_neg, ← integral_const_mul]
  congr 1
  ext y
  ring

theorem integral_pow_two_mul_phi : ∫ y, y ^ 2 * phi y = 1 := by
  have h := integral_pow_add_two_mul_phi 0
  norm_num [integral_phi] at h
  exact h

theorem integral_pow_four_mul_phi : ∫ y, y ^ 4 * phi y = 3 := by
  have h := integral_pow_add_two_mul_phi 2
  rw [integral_pow_two_mul_phi] at h
  norm_num at h
  exact h

theorem integral_pow_six_mul_phi : ∫ y, y ^ 6 * phi y = 15 := by
  have h := integral_pow_add_two_mul_phi 4
  rw [integral_pow_four_mul_phi] at h
  norm_num at h
  exact h

theorem integral_pow_eight_mul_phi : ∫ y, y ^ 8 * phi y = 105 := by
  have h := integral_pow_add_two_mul_phi 6
  rw [integral_pow_six_mul_phi] at h
  norm_num at h
  exact h

theorem integral_pow_two_gaussianReal : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_gaussianReal_eq_mul, integral_pow_two_mul_phi]

theorem integral_pow_four_gaussianReal : ∫ y, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_mul, integral_pow_four_mul_phi]

theorem integral_pow_six_gaussianReal : ∫ y, y ^ 6 ∂gaussianReal 0 1 = 15 := by
  rw [integral_gaussianReal_eq_mul, integral_pow_six_mul_phi]

theorem integral_pow_eight_gaussianReal : ∫ y, y ^ 8 ∂gaussianReal 0 1 = 105 := by
  rw [integral_gaussianReal_eq_mul, integral_pow_eight_mul_phi]

theorem integral_id_gaussianReal_zero_one : ∫ y, y ∂gaussianReal 0 1 = 0 := by
  simp

theorem integrable_const_mul_pow_gaussianReal (k : ℕ) (r : ℝ) :
    Integrable (fun y : ℝ ↦ r * y ^ k) (gaussianReal 0 1) :=
  (integrable_pow_gaussianReal k).const_mul r

theorem integrable_even_poly_gaussianReal (a b c d e : ℝ) :
    Integrable (fun y : ℝ ↦ a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6 + e * y ^ 8)
      (gaussianReal 0 1) :=
  ((((integrable_const a).add (integrable_const_mul_pow_gaussianReal 2 b)).add
    (integrable_const_mul_pow_gaussianReal 4 c)).add
      (integrable_const_mul_pow_gaussianReal 6 d)).add
    (integrable_const_mul_pow_gaussianReal 8 e)

theorem integral_even_poly_gaussianReal (a b c d e : ℝ) :
    ∫ y, (a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6 + e * y ^ 8) ∂gaussianReal 0 1 =
      a + b + 3 * c + 15 * d + 105 * e := by
  have i := integrable_const_mul_pow_gaussianReal
  have i0 : Integrable (fun _ : ℝ ↦ a) (gaussianReal 0 1) := integrable_const a
  have i1 : Integrable (fun y : ℝ ↦ a + b * y ^ 2) (gaussianReal 0 1) := i0.add (i 2 b)
  have i2 : Integrable (fun y : ℝ ↦ a + b * y ^ 2 + c * y ^ 4) (gaussianReal 0 1) :=
    i1.add (i 4 c)
  have i3 : Integrable (fun y : ℝ ↦ a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6) (gaussianReal 0 1) :=
    i2.add (i 6 d)
  rw [integral_add i3 (i 8 e), integral_add i2 (i 6 d), integral_add i1 (i 4 c),
    integral_add i0 (i 2 b), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pow_two_gaussianReal, integral_pow_four_gaussianReal,
    integral_pow_six_gaussianReal, integral_pow_eight_gaussianReal]
  have h0 : ∫ _y : ℝ, a ∂gaussianReal 0 1 = a := by simp
  rw [h0]
  ring

theorem integral_linear_quadratic_gaussianReal (a b d : ℝ) :
    ∫ w, (a + b * w + d * w ^ 2) ∂gaussianReal 0 1 = a + d := by
  have i0 : Integrable (fun _ : ℝ ↦ a) (gaussianReal 0 1) := integrable_const a
  have i1 : Integrable (fun w : ℝ ↦ b * w) (gaussianReal 0 1) := by
    simpa using integrable_const_mul_pow_gaussianReal 1 b
  have i2 : Integrable (fun w : ℝ ↦ a + b * w) (gaussianReal 0 1) := i0.add i1
  rw [integral_add i2 (integrable_const_mul_pow_gaussianReal 2 d),
    integral_add i0 i1, integral_const_mul, integral_const_mul, integral_pow_two_gaussianReal,
    integral_id_gaussianReal_zero_one]
  have h0 : ∫ _y : ℝ, a ∂gaussianReal 0 1 = a := by simp
  rw [h0]
  ring

theorem map_add_gaussianReal {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ ρ * p.1 + √(1 - ρ ^ 2) * p.2) = gaussianReal 0 1 := by
  have h : (fun p : ℝ × ℝ ↦ ρ * p.1 + √(1 - ρ ^ 2) * p.2) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map (ρ * ·) (√(1 - ρ ^ 2) * ·) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_mul]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext
    simp [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ ^ 2)]

theorem integrable_comp_add_gaussianReal {F : ℝ → ℝ}
    (hF : Integrable F (gaussianReal 0 1)) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ F (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hF' := hF
  rw [← map_add_gaussianReal hρ] at hF'
  exact hF'.comp_measurable (by fun_prop)

theorem integral_integral_comp_add_gaussianReal {F : ℝ → ℝ}
    (hF : Integrable F (gaussianReal 0 1)) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    ∫ y, ∫ w, F (ρ * y + √(1 - ρ ^ 2) * w) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ∫ y, F y ∂gaussianReal 0 1 := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ ρ * p.1 + √(1 - ρ ^ 2) * p.2) := by fun_prop
  have hF' := hF
  rw [← map_add_gaussianReal hρ] at hF'
  rw [← integral_prod _ (integrable_comp_add_gaussianReal hF hρ)]
  conv_rhs => rw [← map_add_gaussianReal hρ]
  rw [integral_map hm.aemeasurable hF'.1]

theorem phi_zero_sub_phi_le (x : ℝ) : phi 0 - phi x ≤ phi 0 * (x ^ 2 / 2) := by
  rw [phi_eq_mul_exp 0 x]
  have he := add_one_le_exp ((0 ^ 2 - x ^ 2) / 2)
  have hp := phi_pos 0
  nlinarith [mul_le_mul_of_nonneg_left he hp.le]

theorem abs_phi_sub_phi_zero_le (x : ℝ) : |phi x - phi 0| ≤ phi 0 * (x ^ 2 / 2) := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [phi_le x])]
  exact phi_zero_sub_phi_le x

theorem normalCdf_sub_eq_integral (z : ℝ) :
    normalCdf z - 1 / 2 - phi 0 * z = ∫ x in (0 : ℝ)..z, (phi x - phi 0) := by
  rw [intervalIntegral.integral_sub (continuous_phi.intervalIntegrable 0 z)
    intervalIntegrable_const, normalCdf_eq]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem abs_normalCdf_sub_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    |normalCdf z - 1 / 2 - phi 0 * z| ≤ phi 0 * |z| ^ 3 / 6 := by
  rw [normalCdf_sub_eq_integral, abs_of_nonneg hz, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hz
    (f := fun x ↦ phi x - phi 0) (g := fun x ↦ phi 0 * (x ^ 2 / 2))
    (ae_of_all _ fun x _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_phi_sub_phi_zero_le x)
    ((continuous_const.mul ((continuous_pow 2).div_const 2)).intervalIntegrable 0 z)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
  push_cast
  ring

theorem abs_normalCdf_sub_le (z : ℝ) :
    |normalCdf z - 1 / 2 - phi 0 * z| ≤ phi 0 * |z| ^ 3 / 6 := by
  rcases le_total 0 z with hz | hz
  · exact abs_normalCdf_sub_le_of_nonneg hz
  · have h := abs_normalCdf_sub_le_of_nonneg (neg_nonneg.2 hz)
    rw [normalCdf_neg, abs_neg] at h
    rw [show normalCdf z - 1 / 2 - phi 0 * z = -(1 - normalCdf z - 1 / 2 - phi 0 * -z) by ring,
      abs_neg]
    exact h

theorem abs_sq_sub_one_eq (y : ℝ) :
    |y ^ 2 - 1| = (y ^ 2 - 1) + 2 * (Icc (-1 : ℝ) 1).indicator (fun y ↦ 1 - y ^ 2) y := by
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have h : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    rw [indicator_of_mem hy, abs_of_nonpos (by linarith)]
    ring
  · have h : 1 ≤ y ^ 2 := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy <;> nlinarith
    rw [indicator_of_notMem hy, abs_of_nonneg (by linarith)]
    ring

theorem integral_Icc_one_sub_sq_mul_phi :
    ∫ y in Icc (-1 : ℝ) 1, (1 - y ^ 2) * phi y = 2 * phi 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun y ↦ y * phi y) ((1 - y ^ 2) * phi y) y := by
    intro y _
    convert (hasDerivAt_id' y).mul (hasDerivAt_phi y) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub (continuous_pow 2)).mul continuous_phi).intervalIntegrable _ _),
    phi_neg]
  ring

theorem integral_abs_sq_sub_one_gaussianReal :
    ∫ y, |y ^ 2 - 1| ∂gaussianReal 0 1 = 4 * phi 1 := by
  have hi : Integrable (fun y : ℝ ↦ y ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have hb : Integrable (fun y : ℝ ↦ 2 * (Icc (-1 : ℝ) 1).indicator (fun y ↦ 1 - y ^ 2) y)
      (gaussianReal 0 1) := by
    refine (((integrable_const (1 : ℝ)).sub (integrable_pow_gaussianReal 2)).indicator
      measurableSet_Icc).const_mul 2
  simp_rw [abs_sq_sub_one_eq]
  rw [integral_add hi hb, integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1),
    integral_pow_two_gaussianReal, integral_const_mul,
    integral_gaussianReal_eq_mul ((Icc (-1 : ℝ) 1).indicator fun y ↦ 1 - y ^ 2)]
  have e : (fun y ↦ (Icc (-1 : ℝ) 1).indicator (fun y ↦ 1 - y ^ 2) y * phi y) =
      (Icc (-1 : ℝ) 1).indicator (fun y ↦ (1 - y ^ 2) * phi y) := by
    funext y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_one_sub_sq_mul_phi]
  have h1 : ∫ _y : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  rw [h1]
  ring

end B0130
