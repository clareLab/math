module

public import SelbergOrthogonality.ComplexStirlingVertical
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open Real Finset

namespace Selberg.GapTwo.Std

open Selberg

theorem norm_log_one_add_le_two {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖Complex.log (1 + u)‖ ≤ 2 * ‖u‖ := by
  have h1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  have h := Complex.norm_log_one_add_sub_self_le h1
  have h2 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ := by
    have hp : 0 < 1 - ‖u‖ := by linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← div_eq_inv_mul,
      div_le_iff₀ hp]
    nlinarith [norm_nonneg u]
  calc ‖Complex.log (1 + u)‖ = ‖(Complex.log (1 + u) - u) + u‖ := by rw [sub_add_cancel]
    _ ≤ ‖Complex.log (1 + u) - u‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 2 * ‖u‖ := by linarith

theorem norm_log_one_add_sub_le_sq {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have h1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  refine (Complex.norm_log_one_add_sub_self_le h1).trans ?_
  have hp : 0 < 1 - ‖u‖ := by linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith

theorem abs_arg_le_of_re {z : ℂ} (hz : z ≠ 0) (h : -|z.im| ≤ z.re) : |z.arg| ≤ 3 * π / 4 := by
  by_cases hre : 0 ≤ z.re
  · have := Complex.abs_arg_le_pi_div_two_iff.mpr hre
    linarith [pi_pos]
  push Not at hre
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him : z.re ^ 2 ≤ z.im ^ 2 := by
    have : |z.re| ≤ |z.im| := by rw [abs_of_neg hre]; linarith
    exact sq_le_sq.mpr (by simpa using this)
  have hq : 1 / Real.sqrt 2 ≤ |z.im| / ‖z‖ := by
    rw [div_le_div_iff₀ (by positivity) hn, one_mul]
    have h2 : ‖z‖ ≤ Real.sqrt 2 * |z.im| := by
      rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (abs_nonneg z.im), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by rw [hsq, sq_abs]; linarith)
    linarith
  have hs : Real.arcsin (1 / Real.sqrt 2) = π / 4 := by
    rw [show (1 : ℝ) / Real.sqrt 2 = Real.sin (π / 4) by
      rw [Real.sin_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    exact Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have hmono : π / 4 ≤ Real.arcsin (|z.im| / ‖z‖) := hs ▸ Real.arcsin_le_arcsin hq
  rcases le_or_gt 0 z.im with hi | hi
  · rw [Complex.arg_of_re_neg_of_im_nonneg hre hi]
    have e : (-z).im / ‖z‖ = -(|z.im| / ‖z‖) := by rw [abs_of_nonneg hi, Complex.neg_im, neg_div]
    rw [e, Real.arcsin_neg]
    have hle : Real.arcsin (|z.im| / ‖z‖) ≤ π / 2 := Real.arcsin_le_pi_div_two _
    rw [abs_le]
    constructor <;> linarith
  · rw [Complex.arg_of_re_neg_of_im_neg hre hi]
    have e : (-z).im / ‖z‖ = |z.im| / ‖z‖ := by rw [abs_of_neg hi, Complex.neg_im]
    rw [e]
    have hle : Real.arcsin (|z.im| / ‖z‖) ≤ π / 2 := Real.arcsin_le_pi_div_two _
    rw [abs_le]
    constructor <;> linarith

theorem log_mul_one_add {z u : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ 3 * π / 4) (hu : ‖u‖ ≤ 1 / 4) :
    Complex.log (z * (1 + u)) = Complex.log z + Complex.log (1 + u) := by
  have hu1 : 1 + u ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu
    norm_num at hu
  have hl := norm_log_one_add_le_two (hu.trans (by norm_num))
  have ha : |(1 + u).arg| ≤ 1 / 2 := by
    rw [← Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans (hl.trans (by linarith))
  refine Complex.log_mul hz hu1 ⟨?_, ?_⟩
  · rw [abs_le] at harg ha; linarith [Real.pi_gt_three]
  · rw [abs_le] at harg ha; linarith [Real.pi_gt_three]

theorem stirlingLog_shift {z a : ℂ} {B : ℝ} (hz : z ≠ 0) (harg : |z.arg| ≤ 3 * π / 4)
    (ha : ‖a‖ ≤ B) (hB : 1 ≤ B) (hzB : 4 * B ≤ ‖z‖) :
    ‖stirlingLog (z + a) - stirlingLog z - a * Complex.log z‖ ≤ 4 * B ^ 2 / ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set w := a / z with hw
  have hw₀ : ‖w‖ ≤ B / ‖z‖ := by
    rw [hw, norm_div]; exact div_le_div_of_nonneg_right ha hp.le
  have hw₁ : ‖w‖ ≤ 1 / 4 := hw₀.trans ((div_le_iff₀ hp).2 (by linarith))
  have hza : z + a = z * (1 + w) := by rw [hw]; field_simp
  have hlog : Complex.log (z + a) = Complex.log z + Complex.log (1 + w) := by
    rw [hza]; exact log_mul_one_add hz harg hw₁
  have hmodel : stirlingLog (z + a) - stirlingLog z - a * Complex.log z =
      (z + a - 1 / 2) * (Complex.log (1 + w) - w) + (a - 1 / 2) * w := by
    unfold stirlingLog
    rw [hlog, hw]
    field_simp
    ring
  have hnorm := norm_log_one_add_sub_le_sq (hw₁.trans (by norm_num))
  have hshift : ‖a - 1 / 2‖ ≤ 2 * B := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  have hbase : ‖z + a - 1 / 2‖ ≤ 2 * ‖z‖ := by
    calc ‖z + a - 1 / 2‖ ≤ ‖z‖ + ‖a - 1 / 2‖ := by rw [add_sub_assoc]; exact norm_add_le _ _
      _ ≤ 2 * ‖z‖ := by linarith
  rw [hmodel]
  calc _ ≤ ‖z + a - 1 / 2‖ * ‖Complex.log (1 + w) - w‖ + ‖a - 1 / 2‖ * ‖w‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (2 * ‖z‖) * (B / ‖z‖) ^ 2 + (2 * B) * (B / ‖z‖) := by
        gcongr
        exact hnorm.trans (pow_le_pow_left₀ (norm_nonneg _) hw₀ 2)
    _ = 4 * B ^ 2 / ‖z‖ := by field_simp; ring

theorem gamma_add_nat_eq_prod (z : ℂ) (hz : ∀ k : ℕ, z + k ≠ 0) (N : ℕ) :
    Complex.Gamma (z + N) = (∏ k ∈ range N, (z + k)) * Complex.Gamma z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hz N), ih, prod_range_succ]
    ring

theorem prod_eq_exp_sum_log (z : ℂ) (hz : ∀ k : ℕ, z + k ≠ 0) (N : ℕ) :
    ∏ k ∈ range N, (z + k) = Complex.exp (∑ k ∈ range N, Complex.log (z + k)) := by
  rw [Complex.exp_sum]
  exact prod_congr rfl fun k _ => (Complex.exp_log (hz k)).symm

theorem gamma_strip : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X : ℝ, 1 ≤ X → ∃ Y C : ℝ, 0 < Y ∧ 0 ≤ C ∧
    ∀ z : ℂ, |z.re| ≤ X → Y ≤ |z.im| →
      ∃ E : ℂ, ‖E‖ ≤ C / ‖z‖ ∧ Complex.Gamma z = C₀ * Complex.exp (stirlingLog z + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := complexStirling
  refine ⟨C₀, hC₀, fun X hX => ?_⟩
  set N : ℕ := ⌈X⌉₊ + 1 with hN
  have hNX : X + 1 ≤ N := by
    rw [hN, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil X]
  have hN1 : (1 : ℝ) ≤ N := by linarith
  refine ⟨8 * N + X, 6 * N ^ 2 + 16, by positivity, by positivity, fun z hre him => ?_⟩
  have hY : 8 * N ≤ |z.im| := by linarith
  have himpos : 0 < |z.im| := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at himpos; exact lt_irrefl _ himpos
  have hnz : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hnz2 : ‖z‖ ≤ 2 * |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hzk : ∀ k : ℕ, z + k ≠ 0 := by
    intro k h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at this
    rw [this, abs_zero] at himpos
    exact lt_irrefl _ himpos
  have harg : |z.arg| ≤ 3 * π / 4 := abs_arg_le_of_re hz0 (by linarith [neg_abs_le z.re])
  have hpos : 0 < (z + N).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [neg_abs_le z.re]
  have hzN : ‖z‖ / 2 ≤ ‖z + N‖ := by
    have : |z.im| ≤ ‖z + N‖ := by
      simpa only [Complex.add_im, Complex.natCast_im, add_zero] using Complex.abs_im_le_norm (z + N)
    linarith
  have h2 : 2 ≤ ‖z + N‖ := by linarith
  have hR := stirlingRemainder_bound hpos h2
  have hR' : ‖stirlingRemainder (z + N)‖ ≤ 16 / ‖z‖ := by
    refine hR.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hsh := stirlingLog_shift (a := (N : ℂ)) hz0 harg (by simp) hN1 (by linarith)
  have hlogk : ∀ k ∈ range N, Complex.log (z + k) = Complex.log z + Complex.log (1 + k / z) := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hk).le
    have e : z + k = z * (1 + k / z) := by field_simp
    rw [e]
    refine log_mul_one_add hz0 harg ?_
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    linarith
  have hlogb : ∀ k ∈ range N, ‖Complex.log (1 + (k : ℂ) / z)‖ ≤ 2 * N / ‖z‖ := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hk).le
    have hu : ‖(k : ℂ) / z‖ ≤ N / ‖z‖ := by
      rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hk' (norm_nonneg _)
    have hu' : ‖(k : ℂ) / z‖ ≤ 1 / 2 := hu.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
    refine (norm_log_one_add_le_two hu').trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  set E₁ := stirlingLog (z + N) - stirlingLog z - (N : ℂ) * Complex.log z with hE₁
  set S := ∑ k ∈ range N, Complex.log (1 + (k : ℂ) / z) with hS
  have hSb : ‖S‖ ≤ 2 * N ^ 2 / ‖z‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hlogb).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  refine ⟨E₁ + stirlingRemainder (z + N) - S, ?_, ?_⟩
  · calc ‖E₁ + stirlingRemainder (z + N) - S‖ ≤ ‖E₁‖ + ‖stirlingRemainder (z + N)‖ + ‖S‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ 4 * N ^ 2 / ‖z‖ + 16 / ‖z‖ + 2 * N ^ 2 / ‖z‖ := by gcongr
      _ = (6 * N ^ 2 + 16) / ‖z‖ := by ring
  · have hGN := hG (z + N) hpos
    have hprod := gamma_add_nat_eq_prod z hzk N
    rw [prod_eq_exp_sum_log z hzk N, sum_congr rfl hlogk, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, hGN] at hprod
    have hne : Complex.exp ((N : ℂ) * Complex.log z + S) ≠ 0 := Complex.exp_ne_zero _
    have key : Complex.Gamma z = C₀ * Complex.exp (stirlingLog (z + N) + stirlingRemainder (z + N)) /
        Complex.exp ((N : ℂ) * Complex.log z + S) := by
      rw [eq_div_iff hne, hprod, ← hS]; ring
    rw [key, mul_div_assoc, ← Complex.exp_sub]
    congr 2
    rw [hE₁]; ring

theorem log_real_mul_pos {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : w ≠ 0) :
    Complex.log (b * w) = Real.log b + Complex.log w := Complex.log_ofReal_mul hb hw

theorem log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - π * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

theorem log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + π * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

theorem gamma_affine : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ B X b : ℝ, 1 ≤ B → 0 ≤ X → b ≠ 0 →
    ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧ ∀ a w : ℂ, ‖a‖ ≤ B → |w.re| ≤ X → V ≤ |w.im| →
      ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ∧ Complex.Gamma (a + b * w) =
        C₀ * Complex.exp ((a + b * w - 1 / 2) * Complex.log (b * w) - b * w + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := gamma_strip
  refine ⟨C₀, hC₀, fun B X b hB hX hb => ?_⟩
  have hbp : 0 < |b| := abs_pos.mpr hb
  obtain ⟨Y, C, hY, hC, hGs⟩ := hG (B + |b| * X + 1) (by nlinarith [abs_nonneg b])
  set V := (Y + 4 * B) / |b| + X + 1 with hV
  have hV0 : 0 < V := by positivity
  refine ⟨V, (4 * B ^ 2 + 2 * C) / |b|, hV0, by positivity, fun a w ha hre him => ?_⟩
  have hdiv : 0 ≤ (Y + 4 * B) / |b| := by positivity
  have hbV : Y + 4 * B ≤ |b| * |w.im| := by
    have : (Y + 4 * B) / |b| ≤ |w.im| := by linarith
    rw [div_le_iff₀ hbp] at this
    linarith [mul_comm (|w.im|) (|b|)]
  have hXim : X ≤ |w.im| := by linarith
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_im, abs_zero] at him; linarith
  have hnw : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  set z := (b : ℂ) * w with hz
  have hzn : ‖z‖ = |b| * ‖w‖ := by rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) hw0
  have hzre : z.re = b * w.re := by simp [hz]
  have hzim : z.im = b * w.im := by simp [hz]
  have hzarg : |z.arg| ≤ 3 * π / 4 := by
    refine abs_arg_le_of_re hz0 ?_
    rw [hzre, hzim, abs_mul]
    have h1 : |b| * |w.re| ≤ |b| * |w.im| := mul_le_mul_of_nonneg_left (hre.trans hXim) hbp.le
    have h2 := neg_abs_le (b * w.re)
    rw [abs_mul] at h2
    linarith
  have hzB : 4 * B ≤ ‖z‖ := by
    rw [hzn]; nlinarith [mul_le_mul_of_nonneg_left hnw hbp.le]
  have hsh := stirlingLog_shift hz0 hzarg ha hB hzB
  have hare : |(a + z).re| ≤ B + |b| * X + 1 := by
    rw [Complex.add_re, hzre]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := Complex.abs_re_le_norm a
    nlinarith [mul_le_mul_of_nonneg_left hre hbp.le]
  have haim : Y ≤ |(a + z).im| := by
    rw [Complex.add_im, hzim]
    have h1 := Complex.abs_im_le_norm a
    have h2 : |b * w.im| ≤ |a.im + b * w.im| + |a.im| := by
      calc |b * w.im| = |(a.im + b * w.im) - a.im| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rw [abs_mul] at h2
    linarith
  obtain ⟨E₃, hE₃, hΓ⟩ := hGs (a + z) hare haim
  have haz : |b| * ‖w‖ / 2 ≤ ‖a + z‖ := by
    have h1 : ‖z‖ ≤ ‖a + z‖ + ‖a‖ := by
      calc ‖z‖ = ‖(a + z) - a‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [hzn] at h1 hzB
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨stirlingLog (z + a) - stirlingLog z - a * Complex.log z + E₃, ?_, ?_⟩
  · calc _ ≤ ‖stirlingLog (z + a) - stirlingLog z - a * Complex.log z‖ + ‖E₃‖ := norm_add_le _ _
      _ ≤ 4 * B ^ 2 / ‖z‖ + C / ‖a + z‖ := add_le_add hsh hE₃
      _ ≤ 4 * B ^ 2 / (|b| * ‖w‖) + C / (|b| * ‖w‖ / 2) := by
          rw [hzn]
          gcongr
      _ = (4 * B ^ 2 + 2 * C) / |b| / ‖w‖ := by field_simp
  · rw [hΓ, add_comm a z]
    congr 2
    unfold stirlingLog
    ring

end Selberg.GapTwo.Std
