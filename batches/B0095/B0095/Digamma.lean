module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
public import SelbergOrthogonality.Recovery.Trigamma
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

namespace B0095

open Complex Set MeasureTheory Filter Topology

theorem integral_abs_div_sq_add_sq_le (y N : ℝ) :
    ∫ u in (0 : ℝ)..N, |y| / (u ^ 2 + y ^ 2) ≤ Real.pi / 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [abs_zero, zero_div, intervalIntegral.integral_zero]
    positivity
  have hy' : 0 < |y| := abs_pos.mpr hy
  have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
  have hderiv : ∀ u ∈ uIcc 0 N,
      HasDerivAt (fun u => Real.arctan (u / |y|)) (|y| / (u ^ 2 + y ^ 2)) u := by
    intro u _
    have h := (Real.hasDerivAt_arctan (u / |y|)).comp u ((hasDerivAt_id u).div_const |y|)
    have e : 1 / (1 + (u / |y|) ^ 2) * (1 / |y|) = |y| / (u ^ 2 + y ^ 2) := by
      rw [div_pow, ← sq_abs y]
      field_simp
      ring
    rw [← e]
    exact h
  have hcont : Continuous fun u : ℝ => |y| / (u ^ 2 + y ^ 2) :=
    continuous_const.div (by fun_prop) fun u => (add_pos_of_nonneg_of_pos (sq_nonneg u) hy2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [zero_div, Real.arctan_zero, sub_zero]
  exact (Real.arctan_lt_pi_div_two _).le

theorem sum_abs_div_sq_add_sq_le {x y : ℝ} (hx : 1 / 2 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range N, |y| / ((n + x) ^ 2 + y ^ 2) ≤ 1 + Real.pi / 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [abs_zero, zero_div, Finset.sum_const_zero]
    positivity
  have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  rw [Finset.sum_range_succ']
  have hx0 : 0 < x := by linarith
  have h0 : |y| / ((((0 : ℕ) : ℝ) + x) ^ 2 + y ^ 2) ≤ 1 := by
    rw [Nat.cast_zero, zero_add, div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - |y|), sq_abs y, abs_nonneg y]
  set f : ℝ → ℝ := fun u => |y| / (u ^ 2 + y ^ 2) with hf
  have hanti : AntitoneOn f (Icc 0 (0 + (M : ℝ))) := by
    intro u hu v hv huv
    exact div_le_div_of_nonneg_left (abs_nonneg y) (add_pos_of_nonneg_of_pos (sq_nonneg u) hy2)
      (by nlinarith [hu.1])
  have h1 : ∑ i ∈ Finset.range M, |y| / ((((i + 1 : ℕ) : ℝ) + x) ^ 2 + y ^ 2) ≤
      ∑ i ∈ Finset.range M, f (0 + ((i + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [hf, zero_add]
    exact div_le_div_of_nonneg_left (abs_nonneg y) (add_pos_of_nonneg_of_pos (sq_nonneg _) hy2)
      (by nlinarith)
  have h2 := hanti.sum_le_integral
  have h3 := integral_abs_div_sq_add_sq_le y (0 + (M : ℝ))
  linarith

theorem abs_im_digamma_le {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    |(digamma z).im| ≤ 1 + Real.pi / 2 := by
  have hz' : ∀ n : ℕ, z ≠ -n := fun n h => by
    have := congrArg Complex.re h
    simp only [neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have him := Complex.hasSum_im (hasSum_digamma hz')
  have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)).im =
      z.im / ((n + z.re) ^ 2 + z.im ^ 2) := by
    intro n
    rw [sub_im, one_div, one_div, inv_im, inv_im]
    simp only [add_im, natCast_im, one_im, add_zero, zero_add, normSq_apply, add_re, natCast_re,
      one_re]
    ring
  simp only [hterm, add_im, ofReal_im, add_zero] at him
  refine le_of_tendsto' him.tendsto_sum_nat.abs fun N => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e : ∀ n ∈ Finset.range N, |z.im / ((n + z.re) ^ 2 + z.im ^ 2)| =
      |z.im| / ((n + z.re) ^ 2 + z.im ^ 2) := fun n _ => by
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + z.re) ^ 2 + z.im ^ 2)]
  rw [Finset.sum_congr rfl e]
  exact sum_abs_div_sq_add_sq_le hz N

theorem abs_log_sq_add_sq_sub_le {x y : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) :
    |Real.log (x ^ 2 + y ^ 2) - Real.log (1 + y ^ 2)| ≤ 2 := by
  have hl4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have ha : Real.log (x ^ 2 + y ^ 2) ≤ Real.log 4 + Real.log (1 + y ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have hb : Real.log (1 + y ^ 2) ≤ Real.log 4 + Real.log (x ^ 2 + y ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by nlinarith)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  rw [abs_le]
  constructor <;> linarith

def digammaConstant : ℝ := ∑' n : ℕ, ((1 / 2 + (n : ℝ)) ^ 2)⁻¹

theorem digammaConstant_nonneg : 0 ≤ digammaConstant := tsum_nonneg fun n => by positivity

theorem abs_re_digamma_sub_log_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 2) :
    |(digamma z).re - Real.log (1 + z.im ^ 2) / 2| ≤ digammaConstant + 1 := by
  have h := Selberg.digamma_re_sub_log_le (x0 := 1 / 2) (by norm_num) h1
  have hn : Real.log ‖z‖ = Real.log (z.re ^ 2 + z.im ^ 2) / 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
  have hl := abs_log_sq_add_sq_sub_le (y := z.im) h1 h2
  rw [hn] at h
  have e : (digamma z).re - Real.log (1 + z.im ^ 2) / 2 =
      ((digamma z).re - Real.log (z.re ^ 2 + z.im ^ 2) / 2) +
        (Real.log (z.re ^ 2 + z.im ^ 2) - Real.log (1 + z.im ^ 2)) / 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  unfold digammaConstant
  linarith

def digammaStripConstant : ℝ := digammaConstant + 10 + Real.pi / 2

theorem digamma_strip_bound {w : ℂ} (h1 : -(3 / 8) ≤ w.re) (h2 : w.re ≤ 7 / 8)
    (h3 : 1 / 4 ≤ ‖w‖) :
    |(digamma w).re - Real.log (1 + w.im ^ 2) / 2| ≤ digammaStripConstant ∧
      |(digamma w).im| ≤ digammaStripConstant := by
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at h3; norm_num at h3
  have hw : ∀ m : ℕ, w ≠ -m := by
    intro m hm
    rcases m with _ | m
    · exact hw0 (by simpa using hm)
    · have := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at this
      push_cast at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrec := digamma_apply_add_one w hw
  have hd : digamma w = digamma (w + 1) - w⁻¹ := by rw [hrec]; ring
  have hinv : ‖w⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    calc ‖w‖⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 4 := by norm_num
  have hre1 : 1 / 2 ≤ (w + 1).re := by simp; linarith
  have hre2 : (w + 1).re ≤ 2 := by simp; linarith
  have him1 : (w + 1).im = w.im := by simp
  have hA := abs_re_digamma_sub_log_le hre1 hre2
  have hB := abs_im_digamma_le hre1
  rw [him1] at hA
  have hr := abs_re_le_norm w⁻¹
  have hi := abs_im_le_norm w⁻¹
  have hc := digammaConstant_nonneg
  have hπ := Real.pi_pos
  rw [hd, sub_re, sub_im]
  unfold digammaStripConstant
  constructor
  · rw [show (digamma (w + 1)).re - w⁻¹.re - Real.log (1 + w.im ^ 2) / 2 =
      ((digamma (w + 1)).re - Real.log (1 + w.im ^ 2) / 2) - w⁻¹.re by ring]
    refine (abs_sub _ _).trans ?_
    linarith
  · refine (abs_sub _ _).trans ?_
    linarith

theorem abs_log_one_add_sq_sub_le (a b : ℝ) :
    |Real.log (1 + a ^ 2) - Real.log (1 + b ^ 2)| ≤ 2 * Real.log (1 + |a - b|) := by
  have key : ∀ a b : ℝ, 1 + a ^ 2 ≤ (1 + b ^ 2) * (1 + |a - b|) ^ 2 := by
    intro a b
    have h1 : b * (a - b) ≤ |b| * |a - b| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : 2 * |b| ≤ 1 + b ^ 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
    have h3 : (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
    have h4 := abs_nonneg (a - b)
    have h5 := abs_nonneg b
    nlinarith [mul_nonneg h4 (sq_nonneg b), mul_nonneg h4 h5]
  have hpos : ∀ a b : ℝ,
      Real.log (1 + a ^ 2) ≤ Real.log (1 + b ^ 2) + 2 * Real.log (1 + |a - b|) := by
    intro a b
    have e : 2 * Real.log (1 + |a - b|) = Real.log ((1 + |a - b|) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [e, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (key a b)
  have h1 := hpos a b
  have h2 := hpos b a
  rw [abs_sub_comm b a] at h2
  rw [abs_le]
  constructor <;> linarith

end B0095
