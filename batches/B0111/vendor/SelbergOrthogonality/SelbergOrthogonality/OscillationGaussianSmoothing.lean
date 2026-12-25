module

public import SelbergOrthogonality.OscillationSmoothingContour
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Selberg

def gaussianSmoothingKernel (u : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w^2 + (u:ℂ)*w)

theorem gaussianSmoothingKernel_differentiable (u : ℝ) :
    Differentiable ℂ (gaussianSmoothingKernel u) := by
  unfold gaussianSmoothingKernel
  fun_prop

theorem gaussianSmoothingKernel_finiteOrder (u : ℝ) :
    FiniteOrder (gaussianSmoothingKernel u) := by
  refine ⟨1+|u|, by positivity, 2, ?_⟩
  intro w
  rw [gaussianSmoothingKernel, Complex.norm_exp, exp_le_exp]
  refine ((Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_))
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [add_mul, one_mul]
  exact add_le_add (by nlinarith [norm_nonneg w])
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w, sq_nonneg ‖w‖]) (abs_nonneg u))

theorem gaussianSmoothingKernel_vertical_norm (u x t : ℝ) :
    ‖gaussianSmoothingKernel u (line x t)‖ = exp (x^2+u*x)*exp (-t^2) := by
  rw [gaussianSmoothingKernel, Complex.norm_exp, ← exp_add]
  congr 1
  simp only [line, pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
  ring

theorem gaussianSmoothingKernel_div_integrable (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun t => gaussianSmoothingKernel u (line x t) / line x t) := by
  refine ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul
    (exp (x^2+u*x)/|x|)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.div (by unfold gaussianSmoothingKernel line; fun_prop)
      (by unfold line; fun_prop)
    intro t hn
    exact hx (by simpa using congrArg Complex.re hn)
  · refine ae_of_all _ fun t => ?_
    have he : |x| ≤ ‖line x t‖ := by simpa using Complex.abs_re_le_norm (line x t)
    rw [norm_div, gaussianSmoothingKernel_vertical_norm, neg_one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hx) he

def gaussianSmoothingMass (u x : ℝ) : ℂ :=
  ∫ t : ℝ, gaussianSmoothingKernel u (line x t) / line x t

theorem gaussianSmoothingMass_difference (u : ℝ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    gaussianSmoothingMass u x - gaussianSmoothingMass u y =
      gaussianSmoothingMass 0 x - gaussianSmoothingMass 0 y := by
  let F (w : ℂ) := Complex.exp ((u:ℂ)*w)
  have hF : FiniteOrder F := by
    refine ⟨|u|+1, by positivity, 1, fun w => ?_⟩
    unfold F
    rw [Complex.norm_exp, exp_le_exp, pow_one]
    have h := (Complex.re_le_norm ((u:ℂ)*w))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [norm_nonneg w, abs_nonneg u]
  have he (w : ℂ) : F w * gaussianSmoothingKernel 0 w = gaussianSmoothingKernel u w := by
    unfold F gaussianSmoothingKernel
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hh := smoothing_kernel_strip_shift (by unfold F; fun_prop : Differentiable ℂ F) hF
    (gaussianSmoothingKernel_differentiable 0) (gaussianSmoothingKernel_finiteOrder 0)
    hx hy hx₀ hy₀
      (by simpa only [he] using gaussianSmoothingKernel_div_integrable u hx₀)
      (by simpa only [he] using gaussianSmoothingKernel_div_integrable u hy₀)
      (gaussianSmoothingKernel_div_integrable 0 hx₀) (gaussianSmoothingKernel_div_integrable 0 hy₀)
  simp only [he, F, mul_zero, Complex.exp_zero, one_mul] at hh
  exact sub_eq_iff_eq_add.mpr (hh.trans (add_comm _ _))

theorem gaussianSmoothingMass_le (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖gaussianSmoothingMass u x‖ ≤ (exp (x^2+u*x)/|x|)*(∫ t : ℝ, exp (-t^2)) := by
  unfold gaussianSmoothingMass
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (by simpa only [neg_one_mul] using ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul
      (exp (x^2+u*x)/|x|)))
  refine ae_of_all _ fun t => ?_
  have he : |x| ≤ ‖line x t‖ := by simpa using Complex.abs_re_le_norm (line x t)
  rw [norm_div, gaussianSmoothingKernel_vertical_norm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hx) he

theorem gaussianSmoothingMass_right_bound :
    ∃ C ≥ (0:ℝ), ∀ u : ℝ, ‖gaussianSmoothingMass u 1‖ ≤ C*min 1 (exp u) := by
  let I := ∫ t : ℝ, exp (-t^2)
  let R := gaussianSmoothingMass 0 1 - gaussianSmoothingMass 0 (-1)
  have hI : 0 ≤ I := integral_nonneg (fun _ => (exp_pos _).le)
  refine ⟨‖R‖+exp 1*I, by positivity, fun u => ?_⟩
  by_cases hu : u ≤ 0
  · rw [min_eq_right (exp_le_one_iff.mpr hu)]
    have h := gaussianSmoothingMass_le u (x := 1) one_ne_zero
    rw [abs_one, div_one, one_pow, mul_one, exp_add] at h
    refine h.trans ?_
    change exp 1 * exp u * I ≤ _
    rw [mul_right_comm (exp 1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (exp_pos _).le
  · rw [min_eq_left (one_le_exp_iff.mpr (le_of_not_ge hu)), mul_one]
    have h := gaussianSmoothingMass_le u (x := -1) (by norm_num)
    rw [abs_neg, abs_one, div_one, neg_sq, one_pow, mul_neg_one, exp_add] at h
    have he := gaussianSmoothingMass_difference u (x := 1) (y := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show gaussianSmoothingMass u 1 = R + gaussianSmoothingMass u (-1) by
      exact (sub_eq_iff_eq_add).mp he]
    apply (norm_add_le _ _).trans
    apply add_le_add (le_refl ‖R‖) (h.trans _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (by linarith)) (exp_pos _).le) hI |>.trans_eq (by ring)

private theorem gaussianSmoothingMass_negative (x : ℝ) :
    gaussianSmoothingMass 0 (-x) = -gaussianSmoothingMass 0 x := by
  unfold gaussianSmoothingMass
  rw [← integral_neg, ← integral_neg_eq_self (f := fun t => -(gaussianSmoothingKernel 0 (line x t) / line x t))]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have he : line (-x) t = -line x (-t) := by
    unfold line
    push_cast
    ring
  change gaussianSmoothingKernel 0 (line (-x) t) / line (-x) t =
    -(gaussianSmoothingKernel 0 (line x (-t)) / line x (-t))
  simp only [he, gaussianSmoothingKernel, neg_sq, Complex.ofReal_zero, zero_mul, add_zero, div_neg]

private theorem gaussianSmoothingMass_pos {x : ℝ} (hx : 0 < x) :
    0 < (gaussianSmoothingMass 0 x).re := by
  let q (t r : ℝ) := gaussianSmoothingKernel 0 (line x t) * Complex.exp (-line x t*(r:ℂ))
  let G (r : ℝ) := Real.sqrt π * exp (-(r^2)/4)
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have int₁ : Integrable (fun t : ℝ => exp (x^2) * exp (-t^2)) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (exp (x^2))
  have int₂ : Integrable (fun r : ℝ => exp (-x*r)) μ :=
    integrableOn_exp_mul_Ioi (a := -x) (by linarith) (0:ℝ)
  have hProd : Integrable (Function.uncurry q) (volume.prod μ) := by
    refine (int₁.mul_prod int₂).mono' (by unfold Function.uncurry q gaussianSmoothingKernel line; fun_prop) ?_
    refine ae_of_all _ (fun p => ?_)
    rcases p with ⟨t,r⟩
    change ‖q t r‖ ≤ (exp (x^2) * exp (-t^2))*exp (-x*r)
    unfold q
    rw [norm_mul, gaussianSmoothingKernel_vertical_norm, Complex.norm_exp]
    simp only [zero_mul, add_zero, neg_mul, Complex.neg_re, Complex.mul_re, line_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact le_rfl
  have hfirst (t : ℝ) : (∫ r, q t r ∂μ) =
      gaussianSmoothingKernel 0 (line x t) / line x t := by
    unfold q μ
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hx), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, neg_div_neg_eq, one_div, div_eq_mul_inv]
  have hsecond (r : ℝ) : (∫ t : ℝ, q t r) = (G r : ℂ) := by
    have he (t : ℝ) : q t r =
        Complex.exp ((-1:ℂ)*(t:ℂ)^2 + (((2*x-r:ℝ):ℂ)*Complex.I)*(t:ℂ) + ((x^2-x*r:ℝ):ℂ)) := by
      unfold q gaussianSmoothingKernel line
      rw [← Complex.exp_add]
      push_cast
      simp only [zero_mul, add_zero]
      congr 1
      linear_combination ((t:ℂ)^2) * Complex.I_sq
    simp_rw [he]
    rw [integral_cexp_quadratic (b := -1) (by simp)]
    unfold G
    rw [neg_neg, div_one, Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity : 0 ≤ π)]
    push_cast
    congr 2
    rw [mul_pow, Complex.I_sq]
    ring
  have hSwap := integral_integral_swap hProd
  simp_rw [hfirst, hsecond, integral_complex_ofReal] at hSwap
  have hMass : gaussianSmoothingMass 0 x = Complex.ofReal (∫ r, G r ∂μ) := hSwap
  have hG : Integrable G := by
    simpa only [G, show ∀ r : ℝ, -(r^2)/4 = -(1/4:ℝ)*r^2 from fun _ => by ring] using
      (integrable_exp_neg_mul_sq (b := 1/4) (by norm_num)).const_mul (Real.sqrt π)
  have hpos : 0 < ∫ r, G r ∂μ := by
    have hG₁ : Continuous G := by unfold G; fun_prop
    have hG₀ (r : ℝ) : 0 < G r := by unfold G; positivity
    have hi : 0 < ∫ r in (1:ℝ)..2, G r :=
      intervalIntegral.integral_pos (by norm_num) hG₁.continuousOn (fun r _ => (hG₀ r).le)
        ⟨1, by norm_num, hG₀ _⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)] at hi
    exact hi.trans_le (setIntegral_mono_set hG.integrableOn
      (ae_of_all _ (fun r => (hG₀ r).le))
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).eventuallySubset)
  simpa only [hMass, Complex.ofReal_re]
    using hpos

theorem gaussianSmoothingMass_difference_ne_zero {x y : ℝ} (hx : 0 < x) (hy : y < 0) :
    gaussianSmoothingMass 0 x - gaussianSmoothingMass 0 y ≠ 0 := by
  rw [show y = -(-y) by ring, gaussianSmoothingMass_negative, sub_neg_eq_add]
  intro hz
  have he := congrArg Complex.re hz
  rw [Complex.add_re, Complex.zero_re] at he
  linarith [gaussianSmoothingMass_pos hx, gaussianSmoothingMass_pos (neg_pos.mpr hy)]

theorem integrable_polynomial_gaussian (n : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^n * exp (-t^2)) := by
  have ha : Integrable (fun t : ℝ => |t|^n*exp (-t^2)) := by
    have he := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (n:ℝ)) one_pos
      ((by norm_num : (-1:ℝ) < 0).trans_le (Nat.cast_nonneg n))).norm
    simpa only [rpow_natCast, neg_one_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (exp_pos _).le] using he
  have hb : Integrable (fun t : ℝ => exp (-t^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine ((hb.add ha).const_mul ((2:ℝ)^n)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [norm_of_nonneg (by positivity)]
  have hu : 1+|t| ≤ 2*max 1 |t| := by linarith [le_max_left (1:ℝ) |t|, le_max_right (1:ℝ) |t|]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu n) (exp_pos _).le).trans ?_
  have hmax : (max 1 |t|)^n ≤ 1+|t|^n := by
    by_cases he : |t| ≤ 1
    · rw [max_eq_left he, one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right (le_of_not_ge he)]
      exact le_add_of_nonneg_left (by norm_num)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity))
    (exp_pos _).le).trans_eq (by change _ = (2:ℝ)^n * (exp (-t^2)+|t|^n*exp (-t^2)); ring)

def gaussianSmoothingPowerMass (j : ℕ) (u x : ℝ) : ℂ :=
  ∫ t : ℝ, (line x t)^j * gaussianSmoothingKernel u (line x t)

theorem gaussianSmoothingPower_integrable (j : ℕ) (u : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    Integrable (fun t => (line x t)^j * gaussianSmoothingKernel u (line x t)) := by
  refine ((integrable_polynomial_gaussian j).const_mul (exp (x^2+u*x))).mono'
    (by unfold gaussianSmoothingKernel line; fun_prop) (ae_of_all _ (fun t => ?_))
  rw [norm_mul, norm_pow, gaussianSmoothingKernel_vertical_norm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (line_norm_le hx t) j) (by positivity)).trans_eq (by ring)

theorem gaussianSmoothingPowerMass_right_bound (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ u : ℝ, ‖gaussianSmoothingPowerMass j u 1‖ ≤ C*min 1 (exp u) := by
  let G := ∫ t : ℝ, (1+|t|)^j * exp (-t^2)
  have hG : 0 ≤ G := integral_nonneg (fun _ => by positivity)
  refine ⟨exp 1*G, by positivity, fun u => ?_⟩
  have hnorm {x : ℝ} (hx : |x| ≤ 1) :
      ‖gaussianSmoothingPowerMass j u x‖ ≤ exp (x^2+u*x)*G := by
    unfold gaussianSmoothingPowerMass G
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_polynomial_gaussian j).const_mul _) ?_
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, norm_pow, gaussianSmoothingKernel_vertical_norm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (line_norm_le hx t) j) (by positivity)).trans_eq (by ring)
  by_cases hu : u ≤ 0
  · rw [min_eq_right (exp_le_one_iff.mpr hu)]
    have h := hnorm (x := 1) (by norm_num)
    rw [one_pow,mul_one,exp_add] at h
    exact h.trans_eq (by ring)
  · rw [min_eq_left (one_le_exp_iff.mpr (le_of_not_ge hu)), mul_one]
    have hh := entire_integrable_strip_shift (f := fun w => w^j*gaussianSmoothingKernel u w)
      ((differentiable_pow _).mul (gaussianSmoothingKernel_differentiable u))
      ((FiniteOrder.power j).mul (gaussianSmoothingKernel_finiteOrder u))
      (by norm_num : |(1:ℝ)| ≤ 1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (gaussianSmoothingPower_integrable j u (by norm_num : |(1:ℝ)| ≤ 1))
      (gaussianSmoothingPower_integrable j u (by norm_num : |(-1:ℝ)| ≤ 1))
    change gaussianSmoothingPowerMass j u 1 = gaussianSmoothingPowerMass j u (-1) at hh
    rw [hh]
    have h := hnorm (x := -1) (by norm_num)
    rw [neg_sq,one_pow,mul_neg_one,exp_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (by linarith)) (exp_pos _).le) hG).trans_eq (by ring))

end Selberg
