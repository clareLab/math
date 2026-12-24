module

public import B0031.Analytic.Constants
public import B0031.Analytic.Moebius
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0031

open Complex

noncomputable section

private theorem norm_zq_sub_one_le (z : ℂ) (hz : ‖z‖ = 1 / 500) :
    ‖zq z - 1‖ ≤ 8 * Real.pi / 500 := by
  have h4 : 4 * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn : ‖4 * (Real.pi : ℂ) * I * z‖ = 4 * Real.pi / 500 := by
    rw [h4, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi), hz]
    ring
  have h1 : ‖4 * (Real.pi : ℂ) * I * z‖ ≤ 1 := by
    rw [hn]
    linarith [Real.pi_lt_d4]
  calc ‖zq z - 1‖ = ‖Complex.exp (4 * Real.pi * I * z) - 1‖ := rfl
    _ ≤ 2 * ‖4 * (Real.pi : ℂ) * I * z‖ := Complex.norm_exp_sub_one_le h1
    _ = 8 * Real.pi / 500 := by rw [hn]; ring

private theorem norm_wq_sub_le (z : ℂ) (hz : ‖z‖ = 1 / 500) (s : ℝ) (hs : 1 ≤ s) :
    ‖wq z - (s : ℂ)‖ ≤ s - 1 + 8 * Real.pi / 500 + 1 / 1000000 := by
  have he : wq z - (s : ℂ) =
      (zq z - 1) + ((1 / 1000000 : ℝ) : ℂ) * I - ((s - 1 : ℝ) : ℂ) := by
    rw [wq, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h1 : ‖((1 / 1000000 : ℝ) : ℂ) * I‖ = 1 / 1000000 := by
    rw [norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
  have h2 : ‖((s - 1 : ℝ) : ℂ)‖ = s - 1 := Complex.norm_of_nonneg (by linarith)
  rw [he]
  linarith [norm_sub_le ((zq z - 1) + ((1 / 1000000 : ℝ) : ℂ) * I) ((s - 1 : ℝ) : ℂ),
    norm_add_le (zq z - 1) (((1 / 1000000 : ℝ) : ℂ) * I), norm_zq_sub_one_le z hz, h1, h2]

theorem arg_moebius_lower (z : ℂ) (hz : ‖z‖ = 1 / 500) (hx : 0 ≤ z.re) :
    9 / 4000 * z.re ≤ 9 / 1000 / Real.pi * arg (moebius z) := by
  have hpi := Real.pi_pos
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  rw [hz] at hre him
  have hx1 : z.re ≤ 1 / 500 := (le_abs_self z.re).trans hre
  have hy1 : z.im ≤ 1 / 500 := (le_abs_self z.im).trans him
  have hw0 : 1 / 1000000 ≤ (wq z).im := im_wq_ge z hx (by linarith [hx1])
  have hwpos : 0 < (wq z).im := by linarith [hw0]
  have ha0 : 0 ≤ 4 * Real.pi / 500 := by positivity
  have ha1 : 4 * Real.pi / 500 ≤ 1 / 16 := by linarith [Real.pi_lt_d4]
  have hP2 : 0 ≤ 1 - (4 * Real.pi / 500) ^ 2 / 6 := by nlinarith [ha0, ha1]
  have hexp : 1 - 4 * Real.pi / 500 ≤ Real.exp (-4 * Real.pi * z.im) := by
    have h := Real.add_one_le_exp (-4 * Real.pi * z.im)
    have h' : Real.pi * z.im ≤ Real.pi * (1 / 500) := mul_le_mul_of_nonneg_left hy1 hpi.le
    linarith [h, h']
  have hsin : 4 * Real.pi * z.re * (1 - (4 * Real.pi / 500) ^ 2 / 6) ≤
      Real.sin (4 * Real.pi * z.re) := by
    by_cases h0 : z.re = 0
    · rw [h0]
      simp
    · have hu : 0 < 4 * Real.pi * z.re :=
        mul_pos (by positivity) (lt_of_le_of_ne hx (Ne.symm h0))
      have hua : 4 * Real.pi * z.re ≤ 4 * Real.pi / 500 := by
        have h := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
        linarith [h]
      have hsq : (4 * Real.pi * z.re) ^ 2 ≤ (4 * Real.pi / 500) ^ 2 :=
        pow_le_pow_left₀ hu.le hua 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hu.le, Real.sin_gt_sub_cube hu]
  have himq : 4 * Real.pi * z.re *
      ((1 - 4 * Real.pi / 500) * (1 - (4 * Real.pi / 500) ^ 2 / 6)) ≤ (wq z).im := by
    have hl : 0 ≤ 4 * Real.pi * z.re * (1 - (4 * Real.pi / 500) ^ 2 / 6) :=
      mul_nonneg (mul_nonneg (by positivity) hx) hP2
    have hm := mul_le_mul hexp hsin hl (Real.exp_pos _).le
    rw [im_wq, im_zq]
    linarith [hm]
  have hn1 : ‖wq z - ((16 : ℝ) : ℂ)‖ ≤ 15 + 8 * Real.pi / 500 + 1 / 1000000 := by
    linarith [norm_wq_sub_le z hz 16 (by norm_num)]
  have hn2 : ‖wq z - ((65536 : ℝ) : ℂ)‖ ≤ 65535 + 8 * Real.pi / 500 + 1 / 1000000 := by
    linarith [norm_wq_sub_le z hz 65536 (by norm_num)]
  have hN : 0 < ‖wq z - ((16 : ℝ) : ℂ)‖ * ‖wq z - ((65536 : ℝ) : ℂ)‖ :=
    mul_pos (norm_pos_iff.2 (sub_real_ne_zero 16 hwpos))
      (norm_pos_iff.2 (sub_real_ne_zero 65536 hwpos))
  have hNle : ‖wq z - ((16 : ℝ) : ℂ)‖ * ‖wq z - ((65536 : ℝ) : ℂ)‖ ≤
      (15 + 8 * Real.pi / 500 + 1 / 1000000) * (65535 + 8 * Real.pi / 500 + 1 / 1000000) :=
    mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
  have hge := arg_moebius_ge (s₁ := 16) (s₂ := 65536) hwpos (by norm_num)
  rw [← moebius_eq, div_le_iff₀ hN] at hge
  have hΘ0 : 0 ≤ arg (moebius z) := by
    rw [moebius_eq]
    exact Complex.arg_nonneg_iff.2
      (im_moebius_pos (s₁ := 16) (s₂ := 65536) hwpos (by norm_num)).le
  have hD : 0 < (15 + 8 * Real.pi / 500 + 1 / 1000000) *
      (65535 + 8 * Real.pi / 500 + 1 / 1000000) := by positivity
  have h1 := (le_div_iff₀ hD).1 arg_moebius_slope_ge
  have h2 : 65520 * (4 * Real.pi * z.re *
      ((1 - 4 * Real.pi / 500) * (1 - (4 * Real.pi / 500) ^ 2 / 6))) ≤
      arg (moebius z) * ((15 + 8 * Real.pi / 500 + 1 / 1000000) *
        (65535 + 8 * Real.pi / 500 + 1 / 1000000)) := by
    calc _ ≤ 65520 * (wq z).im := mul_le_mul_of_nonneg_left himq (by norm_num)
      _ ≤ arg (moebius z) * (‖wq z - ((16 : ℝ) : ℂ)‖ * ‖wq z - ((65536 : ℝ) : ℂ)‖) := by
          linarith [hge]
      _ ≤ _ := mul_le_mul_of_nonneg_left hNle hΘ0
  rw [div_mul_eq_mul_div₀ (9 / 1000 : ℝ) (arg (moebius z)) Real.pi, le_div_iff₀ hpi]
  have key : 9 / 4000 * z.re * Real.pi * ((15 + 8 * Real.pi / 500 + 1 / 1000000) *
      (65535 + 8 * Real.pi / 500 + 1 / 1000000)) ≤
      9 / 1000 * arg (moebius z) * ((15 + 8 * Real.pi / 500 + 1 / 1000000) *
        (65535 + 8 * Real.pi / 500 + 1 / 1000000)) := by
    calc _ = (9 / 4000 * ((15 + 8 * Real.pi / 500 + 1 / 1000000) *
          (65535 + 8 * Real.pi / 500 + 1 / 1000000))) * (z.re * Real.pi) := by ring
      _ ≤ (4 * (9 / 1000) * 65520 * (1 - 4 * Real.pi / 500) *
          (1 - (4 * Real.pi / 500) ^ 2 / 6)) * (z.re * Real.pi) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hx hpi.le)
      _ = 9 / 1000 * (65520 * (4 * Real.pi * z.re *
          ((1 - 4 * Real.pi / 500) * (1 - (4 * Real.pi / 500) ^ 2 / 6)))) := by ring
      _ ≤ 9 / 1000 * (arg (moebius z) * ((15 + 8 * Real.pi / 500 + 1 / 1000000) *
          (65535 + 8 * Real.pi / 500 + 1 / 1000000))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hD

private def discWeight (n : ℕ) (z : ℂ) : ℂ :=
  -(((n : ℝ) : ℂ) * (-((187 / 200000 : ℝ) : ℂ) * z -
    ((63 / 800 : ℝ) : ℂ) * (((1 / 250000 : ℝ) : ℂ) + z * z) +
    ((9 / 1000 * (1 / 1000000) / Real.pi : ℝ) : ℂ)))

private theorem re_discWeight (n : ℕ) (z : ℂ) :
    (discWeight n z).re = -(n * (-(187 / 200000) * z.re -
      63 / 800 * (1 / 250000 + (z.re * z.re - z.im * z.im)) +
      9 / 1000 * (1 / 1000000) / Real.pi)) := by
  simp only [discWeight, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private theorem disc_max (W : ℂ → ℂ) (hW : Differentiable ℂ W) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖W z‖ ≤ 1) : ‖W 0‖ ≤ 1 := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) r)
    Metric.isBounded_ball hW.diffContOnCl (fun z hz => ?_)
    (subset_closure (Metric.mem_ball_self hr))
  have hs := Metric.frontier_ball_subset_sphere hz
  exact h z (by simpa using hs)

theorem disc_bound (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hS : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 →
      ‖f z‖ ≤ Real.exp (n * (1 / 1000 * z.re - 9 / 1000 / Real.pi * arg (moebius z) +
        9 / 1000 * (1 / 1000000) / Real.pi))) :
    ‖f 0‖ ≤ Real.exp (n * (-(63 / 200000000) + 9 / 1000 * (1 / 1000000) / Real.pi)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hε : (0 : ℝ) ≤ 9 / 1000 * (1 / 1000000) / Real.pi := by positivity
  have hE : Differentiable ℂ (fun z => discWeight n z) := by
    simp only [discWeight]
    fun_prop
  have hWd : Differentiable ℂ (fun z => f z * Complex.exp (discWeight n z)) := hf.fun_mul hE.cexp
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 / 500 → ‖f z * Complex.exp (discWeight n z)‖ ≤ 1 := by
    intro z hz
    have hre := Complex.abs_re_le_norm z
    rw [hz] at hre
    have hx := abs_le.1 hre
    have hsq : z.re * z.re + z.im * z.im = 1 / 250000 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hfz : ‖f z‖ ≤ Real.exp (n * (-(187 / 200000) * z.re -
        63 / 800 * (1 / 250000 + (z.re * z.re - z.im * z.im)) +
        9 / 1000 * (1 / 1000000) / Real.pi)) := by
      rcases le_or_gt 0 z.re with h0 | h0
      · refine (hS z h0 (by linarith [hx.2])).trans (Real.exp_le_exp.2 ?_)
        refine mul_le_mul_of_nonneg_left ?_ hn
        have hxx : z.re * z.re ≤ z.re * (1 / 500) := mul_le_mul_of_nonneg_left hx.2 h0
        linarith [arg_moebius_lower z hz h0, hxx, hsq]
      · refine (hgrowth z).trans (Real.exp_le_exp.2 ?_)
        have hxx : z.re * z.re ≤ z.re * (-(1 / 500)) := mul_le_mul_of_nonpos_left hx.1 h0.le
        have h2 : Real.log 3 ^ 2 / 4 * z.re ^ 2 ≤ 31 / 100 * z.re ^ 2 :=
          mul_le_mul_of_nonneg_right log3_sq_le (sq_nonneg _)
        have h3 : Real.log 3 ^ 2 / 4 * z.re ^ 2 ≤ -(187 / 200000) * z.re -
            63 / 800 * (1 / 250000 + (z.re * z.re - z.im * z.im)) +
            9 / 1000 * (1 / 1000000) / Real.pi := by
          linarith [h2, hxx, hsq, hε]
        calc (n : ℝ) * (Real.log 3 ^ 2 / 4) * z.re ^ 2 =
            n * (Real.log 3 ^ 2 / 4 * z.re ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hn
    rw [norm_mul, Complex.norm_exp, re_discWeight]
    refine (mul_le_mul_of_nonneg_right hfz (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    simp
  have h0 : ‖f 0 * Complex.exp (discWeight n 0)‖ ≤ 1 :=
    disc_max (fun z => f z * Complex.exp (discWeight n z)) hWd (1 / 500) (by norm_num) hcirc
  rw [norm_mul, Complex.norm_exp, re_discWeight, Complex.zero_re, Complex.zero_im] at h0
  refine ((le_div_iff₀ (Real.exp_pos _)).2 h0).trans (le_of_eq ?_)
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

end

end B0031
