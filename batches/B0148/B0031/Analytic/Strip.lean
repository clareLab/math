module

public import B0031.Analytic.Constants
public import B0031.Analytic.Moebius
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace B0031

open Complex

noncomputable section

private theorem strip_max (W : ℂ → ℂ) (M C : ℝ)
    (hd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 → DifferentiableAt ℂ W z)
    (hM : ∀ z : ℂ, 0 < z.re → z.re < 1 / 4 → ‖W z‖ ≤ M)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖W z‖ ≤ C) (h1 : ∀ z : ℂ, z.re = 1 / 4 → ‖W z‖ ≤ C)
    (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 4) : ‖W z‖ ≤ C := by
  refine PhragmenLindelof.vertical_strip (a := 0) (b := 1 / 4) ?_ ?_ h0 h1 hz0 hz1
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    rw [Complex.closure_preimage_re, closure_Ioo (by norm_num)] at hw
    exact (hd w hw.1 hw.2).differentiableWithinAt
  · refine ⟨0, div_pos Real.pi_pos (by norm_num), 0, ?_⟩
    apply Asymptotics.IsBigO.of_bound M
    rw [Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun w hw => by simpa using hM w hw.1 hw.2

private theorem wq_differentiable : Differentiable ℂ wq :=
  show Differentiable ℂ fun z : ℂ => Complex.exp (4 * Real.pi * I * z) + ((1 / 1000000 : ℝ) : ℂ) * I
    by fun_prop

private theorem moebius_differentiableAt {z : ℂ} (hz : 0 < (wq z).im) :
    DifferentiableAt ℂ moebius z := by
  have hmob : moebius = fun w => (wq w - ((65536 : ℝ) : ℂ)) / (wq w - ((16 : ℝ) : ℂ)) :=
    funext moebius_eq
  have hw := wq_differentiable z
  rw [hmob]
  exact (hw.sub_const ((65536 : ℝ) : ℂ)).fun_div (hw.sub_const ((16 : ℝ) : ℂ))
    (sub_real_ne_zero 16 hz)

private theorem arg_moebius_le_offset {w : ℂ} (hw : w.im = 1 / 1000000)
    (hD : 65521 ≤ (w.re - 16) * (w.re - 65536)) :
    arg ((w - ((65536 : ℝ) : ℂ)) / (w - ((16 : ℝ) : ℂ))) ≤ 1 / 1000000 := by
  have him : 0 < w.im := by rw [hw]; norm_num
  have hsq : 0 ≤ w.im ^ 2 := sq_nonneg _
  have hre : 0 < (w.re - 16) * (w.re - 65536) + w.im ^ 2 := by linarith [hD, hsq]
  refine (arg_moebius_le (s₁ := 16) (s₂ := 65536) him (by norm_num) hre).trans ?_
  rw [div_le_iff₀ hre, hw]
  linarith [hD]

private theorem stripWeight_differentiableAt (n : ℕ) {L : ℂ → ℂ} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) :
    DifferentiableAt ℂ (fun w => ((n : ℝ) : ℂ) * (-((1 / 1000 : ℝ) : ℂ) * w +
      ((9 / 1000 / Real.pi : ℝ) : ℂ) * (-I * L w))) z := by
  fun_prop

private def stripWeight (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℝ) : ℂ) * (-((1 / 1000 : ℝ) : ℂ) * z +
    ((9 / 1000 / Real.pi : ℝ) : ℂ) * (-I * Complex.log (moebius z)))

private theorem re_stripWeight (n : ℕ) (z : ℂ) :
    (stripWeight n z).re = n * (-(1 / 1000) * z.re + 9 / 1000 / Real.pi * arg (moebius z)) := by
  simp only [stripWeight, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.log_im]
  ring

private theorem strip_weighted_differentiableAt (n : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    DifferentiableAt ℂ (fun w => f w * Complex.exp (stripWeight n w)) z := by
  have hz : 0 < (wq z).im := by linarith [im_wq_ge z h₀ h₁]
  have hslit : moebius z ∈ slitPlane := by
    rw [moebius_eq]
    exact Complex.mem_slitPlane_iff.2
      (Or.inr (im_moebius_pos (s₁ := 16) (s₂ := 65536) hz (by norm_num)).ne')
  have hl : DifferentiableAt ℂ (fun w => Complex.log (moebius w)) z :=
    (moebius_differentiableAt hz).clog hslit
  have hE : DifferentiableAt ℂ (stripWeight n) z := stripWeight_differentiableAt n hl
  exact (hf z).fun_mul hE.cexp

theorem strip_bound (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hquarter : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * (1 / 1000) / 4))
    (haxis : ∀ t : ℝ, 15 ≤ Real.exp (-4 * Real.pi * t) → Real.exp (-4 * Real.pi * t) ≤ 65537 →
      ‖f (t * I)‖ ≤ Real.exp (-(n * (9 / 1000))))
    (z : ℂ) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    ‖f z‖ ≤ Real.exp (n * (1 / 1000 * z.re - 9 / 1000 / Real.pi * arg (moebius z) +
      9 / 1000 * (1 / 1000000) / Real.pi)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : (0 : ℝ) ≤ 9 / 1000 / Real.pi := by positivity
  have harg : ∀ w : ℂ, 9 / 1000 / Real.pi * arg (moebius w) ≤ 9 / 1000 := by
    intro w
    rw [div_mul_eq_mul_div₀ (9 / 1000 : ℝ) (arg (moebius w)) Real.pi, div_le_iff₀ Real.pi_pos]
    linarith [Complex.arg_le_pi (moebius w)]
  have hnorm : ∀ w : ℂ, ‖f w * Complex.exp (stripWeight n w)‖ =
      ‖f w‖ * Real.exp (n * (-(1 / 1000) * w.re + 9 / 1000 / Real.pi * arg (moebius w))) := by
    intro w
    rw [norm_mul, Complex.norm_exp, re_stripWeight]
  have hD : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 / 4 →
      DifferentiableAt ℂ (fun u => f u * Complex.exp (stripWeight n u)) w :=
    fun w hw₀ hw₁ => strip_weighted_differentiableAt n hf hw₀ hw₁
  have hM : ∀ w : ℂ, 0 < w.re → w.re < 1 / 4 → ‖f w * Complex.exp (stripWeight n w)‖ ≤
      Real.exp (n * (Real.log 3 ^ 2 / 4)) * Real.exp (n * (9 / 1000)) := by
    intro w hw₀ hw₁
    rw [hnorm]
    have h2 : Real.exp (n * (Real.log 3 ^ 2 / 4) * w.re ^ 2) ≤
        Real.exp (n * (Real.log 3 ^ 2 / 4)) := by
      apply Real.exp_le_exp.2
      have hC : (0 : ℝ) ≤ n * (Real.log 3 ^ 2 / 4) := by positivity
      have hx : w.re ^ 2 ≤ 1 := by nlinarith [hw₀, hw₁]
      exact mul_le_of_le_one_right hC hx
    have h3 : Real.exp (n * (-(1 / 1000) * w.re + 9 / 1000 / Real.pi * arg (moebius w))) ≤
        Real.exp (n * (9 / 1000)) := by
      apply Real.exp_le_exp.2
      refine mul_le_mul_of_nonneg_left ?_ hn
      linarith [harg w, hw₀]
    exact mul_le_mul ((hgrowth w).trans h2) h3 (Real.exp_pos _).le (Real.exp_pos _).le
  have hL : ∀ w : ℂ, w.re = 0 → ‖f w * Complex.exp (stripWeight n w)‖ ≤
      Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi)) := by
    intro w hw
    have hwt : w = (w.im : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [hw, Complex.ofReal_zero, zero_add]
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, w = t * I := ⟨w.im, hwt⟩
    rw [hnorm, hw]
    have hz : zq (t * I) = (Real.exp (-4 * Real.pi * t) : ℂ) := zq_left t
    have hcase : (15 ≤ Real.exp (-4 * Real.pi * t) ∧ Real.exp (-4 * Real.pi * t) ≤ 65537) ∨
        65521 ≤ (Real.exp (-4 * Real.pi * t) - 16) * (Real.exp (-4 * Real.pi * t) - 65536) := by
      rcases lt_or_ge (Real.exp (-4 * Real.pi * t)) 15 with h | h
      · right
        nlinarith [mul_pos (by linarith [h] : (0 : ℝ) < 15 - Real.exp (-4 * Real.pi * t))
          (by linarith [h] : (0 : ℝ) < 65537 - Real.exp (-4 * Real.pi * t))]
      · rcases le_or_gt (Real.exp (-4 * Real.pi * t)) 65537 with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · right
          nlinarith [mul_pos (by linarith [h'] : (0 : ℝ) < Real.exp (-4 * Real.pi * t) - 15)
            (by linarith [h'] : (0 : ℝ) < Real.exp (-4 * Real.pi * t) - 65537)]
    rcases hcase with hwin | hfar
    · calc _ ≤ Real.exp (-(n * (9 / 1000))) * Real.exp (n * (9 / 1000)) := by
            refine mul_le_mul (haxis t hwin.1 hwin.2) (Real.exp_le_exp.2 ?_)
              (Real.exp_pos _).le (Real.exp_pos _).le
            refine mul_le_mul_of_nonneg_left ?_ hn
            linarith [harg (t * I)]
        _ = 1 := by rw [← Real.exp_add]; simp
        _ ≤ _ := Real.one_le_exp (by positivity)
    · have hf1 : ‖f (t * I)‖ ≤ 1 := by
        calc ‖f (t * I)‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * ((t : ℂ) * I).re ^ 2) := hgrowth _
          _ = 1 := by rw [hw]; norm_num
      have hre : (wq (t * I)).re = Real.exp (-4 * Real.pi * t) := by
        rw [re_wq, hz, Complex.ofReal_re]
      have him : (wq (t * I)).im = 1 / 1000000 := by
        rw [im_wq, hz, Complex.ofReal_im, zero_add]
      have hΘ : arg (moebius (t * I)) ≤ 1 / 1000000 := by
        rw [moebius_eq]
        exact arg_moebius_le_offset him (by rw [hre]; exact hfar)
      have h4 := mul_le_mul_of_nonneg_left hΘ hc0
      have e : 9 / 1000 / Real.pi * (1 / 1000000) = 9 / 1000 * (1 / 1000000) / Real.pi := by
        ring
      calc _ ≤ 1 * Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi)) := by
            refine mul_le_mul hf1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_one
            refine mul_le_mul_of_nonneg_left ?_ hn
            linarith [h4, e]
        _ = _ := one_mul _
  have hR : ∀ w : ℂ, w.re = 1 / 4 → ‖f w * Complex.exp (stripWeight n w)‖ ≤
      Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi)) := by
    intro w hw
    have hwy : w = 1 / 4 + (w.im : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [hw, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, w = 1 / 4 + y * I := ⟨w.im, hwy⟩
    rw [hnorm, hw]
    have hz : zq (1 / 4 + y * I) = -(Real.exp (-4 * Real.pi * y) : ℂ) := zq_right y
    have hA : 0 < Real.exp (-4 * Real.pi * y) := Real.exp_pos _
    have hre : (wq (1 / 4 + y * I)).re = -Real.exp (-4 * Real.pi * y) := by
      rw [re_wq, hz, Complex.neg_re, Complex.ofReal_re]
    have him : (wq (1 / 4 + y * I)).im = 1 / 1000000 := by
      rw [im_wq, hz, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
    have hΘ : arg (moebius (1 / 4 + y * I)) ≤ 1 / 1000000 := by
      rw [moebius_eq]
      refine arg_moebius_le_offset him ?_
      rw [hre]
      nlinarith [mul_pos hA hA, hA]
    have h4 := mul_le_mul_of_nonneg_left hΘ hc0
    calc _ ≤ Real.exp (n * (1 / 1000) / 4) *
          Real.exp (n * (-(1 / 1000) * (1 / 4) + 9 / 1000 / Real.pi * (1 / 1000000))) := by
          refine mul_le_mul (hquarter y) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_left ?_ hn
          linarith [h4]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hPL : ‖f z * Complex.exp (stripWeight n z)‖ ≤
      Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi)) :=
    strip_max (fun u => f u * Complex.exp (stripWeight n u))
      (Real.exp (n * (Real.log 3 ^ 2 / 4)) * Real.exp (n * (9 / 1000)))
      (Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi))) hD hM hL hR z h₀ h₁
  rw [hnorm] at hPL
  calc ‖f z‖ ≤ Real.exp (n * (9 / 1000 * (1 / 1000000) / Real.pi)) /
        Real.exp (n * (-(1 / 1000) * z.re + 9 / 1000 / Real.pi * arg (moebius z))) :=
        (le_div_iff₀ (Real.exp_pos _)).2 hPL
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

end

end B0031
