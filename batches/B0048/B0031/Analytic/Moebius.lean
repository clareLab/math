module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0031

open Complex

noncomputable section

def zq (z : ℂ) : ℂ := Complex.exp (4 * Real.pi * I * z)

def wq (z : ℂ) : ℂ := zq z + (1 / 1000000 : ℝ) * I

def moebius (z : ℂ) : ℂ := (wq z - 65536) / (wq z - 16)

theorem moebius_eq (z : ℂ) :
    moebius z = (wq z - ((65536 : ℝ) : ℂ)) / (wq z - ((16 : ℝ) : ℂ)) := by
  simp only [moebius, Complex.ofReal_ofNat]

theorem re_wq (z : ℂ) : (wq z).re = (zq z).re := by
  simp only [wq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem im_wq (z : ℂ) : (wq z).im = (zq z).im + 1 / 1000000 := by
  simp only [wq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem zq_left (t : ℝ) : zq (t * I) = (Real.exp (-4 * Real.pi * t) : ℂ) := by
  have h : 4 * (Real.pi : ℂ) * I * (t * I) = ((-4 * Real.pi * t : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (Real.pi : ℂ) * t) * Complex.I_sq
  rw [zq, h, ← Complex.ofReal_exp]

theorem zq_right (y : ℝ) : zq (1 / 4 + y * I) = -(Real.exp (-4 * Real.pi * y) : ℂ) := by
  have h : 4 * (Real.pi : ℂ) * I * (1 / 4 + y * I) =
      (Real.pi : ℂ) * I + ((-4 * Real.pi * y : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (Real.pi : ℂ) * y) * Complex.I_sq
  rw [zq, h, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  ring

private theorem re_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private theorem im_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

theorem im_zq (z : ℂ) :
    (zq z).im = Real.exp (-4 * Real.pi * z.im) * Real.sin (4 * Real.pi * z.re) := by
  have h : 4 * (Real.pi : ℂ) * I * z =
      ((-4 * Real.pi * z.im : ℝ) : ℂ) + ((4 * Real.pi * z.re : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (4 * (Real.pi : ℂ) * (z.im : ℂ)) * Complex.I_sq -
      4 * (Real.pi : ℂ) * I * Complex.re_add_im z
  rw [zq, h, Complex.exp_im, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]

theorem im_wq_ge (z : ℂ) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    1 / 1000000 ≤ (wq z).im := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ 4 * Real.pi * z.re := mul_nonneg (mul_nonneg (by norm_num) hpi.le) h₀
  have hx1 : 4 * Real.pi * z.re ≤ Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hpi.le]
  have hs : 0 ≤ Real.sin (4 * Real.pi * z.re) := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx1
  have hz : 0 ≤ (zq z).im := by
    rw [im_zq]
    exact mul_nonneg (Real.exp_pos _).le hs
  linarith [im_wq z]

theorem sub_real_ne_zero {w : ℂ} (s : ℝ) (hw : 0 < w.im) : w - s ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h'
  linarith

private theorem moebius_im_mul {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) :
    ((w - s₂) / (w - s₁)).im * ‖w - s₁‖ ^ 2 = (s₂ - s₁) * w.im := by
  have hN : Complex.normSq (w - s₁) ≠ 0 := (Complex.normSq_pos.mpr (sub_real_ne_zero s₁ hw)).ne'
  rw [Complex.sq_norm, Complex.div_im, sub_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private theorem moebius_re_mul {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) :
    ((w - s₂) / (w - s₁)).re * ‖w - s₁‖ ^ 2 = (w.re - s₁) * (w.re - s₂) + w.im ^ 2 := by
  have hN : Complex.normSq (w - s₁) ≠ 0 := (Complex.normSq_pos.mpr (sub_real_ne_zero s₁ hw)).ne'
  rw [Complex.sq_norm, Complex.div_re, add_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private theorem moebius_norm_mul {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) :
    ‖(w - s₂) / (w - s₁)‖ * ‖w - s₁‖ = ‖w - s₂‖ := by
  rw [Complex.norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_real_ne_zero s₁ hw))]

private theorem moebius_arg_ge_aux {Q : ℂ} {A B X : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ‖Q‖ * A = B) (hi : Q.im * A ^ 2 = X) (hθ : 0 ≤ arg Q) :
    X / (A * B) ≤ arg Q := by
  have hsin := Complex.norm_mul_sin_arg Q
  have hle := Real.sin_le hθ
  rw [div_le_iff₀ (mul_pos hA hB)]
  calc X = Real.sin (arg Q) * (A * B) := by
        linear_combination (-A ^ 2) * hsin + (Real.sin (arg Q) * A) * hn - hi
    _ ≤ arg Q * (A * B) := mul_le_mul_of_nonneg_right hle (mul_pos hA hB).le

private theorem moebius_arg_le_aux {Q : ℂ} {A X R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hi : Q.im * A ^ 2 = X) (hr : Q.re * A ^ 2 = R) (hθ : 0 ≤ arg Q) :
    arg Q ≤ X / R := by
  have hre : 0 < Q.re := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (pow_pos hA 2).le
    rw [hr] at h'
    linarith
  have habs : |arg Q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan := Real.le_tan hθ (abs_lt.mp habs).2
  rw [Complex.tan_arg, le_div_iff₀ hre] at htan
  rw [le_div_iff₀ hR]
  calc arg Q * R = arg Q * Q.re * A ^ 2 := by linear_combination (-arg Q) * hr
    _ ≤ Q.im * A ^ 2 := mul_le_mul_of_nonneg_right htan (pow_pos hA 2).le
    _ = X := hi

theorem im_moebius_pos {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) (hs : s₁ < s₂) :
    0 < ((w - s₂) / (w - s₁)).im := by
  have h := moebius_im_mul (s₁ := s₁) (s₂ := s₂) hw
  have hA : 0 < ‖w - s₁‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_real_ne_zero s₁ hw)) 2
  have hX : 0 < (s₂ - s₁) * w.im := mul_pos (sub_pos.mpr hs) hw
  by_contra hneg
  have h' := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hA.le
  rw [h] at h'
  linarith

theorem arg_moebius_ge {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) (hs : s₁ < s₂) :
    (s₂ - s₁) * w.im / (‖w - s₁‖ * ‖w - s₂‖) ≤ arg ((w - s₂) / (w - s₁)) := by
  have hA : 0 < ‖w - s₁‖ := norm_pos_iff.mpr (sub_real_ne_zero s₁ hw)
  have hB : 0 < ‖w - s₂‖ := norm_pos_iff.mpr (sub_real_ne_zero s₂ hw)
  have hn := moebius_norm_mul (s₁ := s₁) (s₂ := s₂) hw
  have hi := moebius_im_mul (s₁ := s₁) (s₂ := s₂) hw
  have hθ : 0 ≤ arg ((w - s₂) / (w - s₁)) :=
    Complex.arg_nonneg_iff.mpr (im_moebius_pos hw hs).le
  exact moebius_arg_ge_aux hA hB hn hi hθ

theorem arg_moebius_le {w : ℂ} {s₁ s₂ : ℝ} (hw : 0 < w.im) (hs : s₁ < s₂)
    (hre : 0 < (w.re - s₁) * (w.re - s₂) + w.im ^ 2) :
    arg ((w - s₂) / (w - s₁)) ≤
      (s₂ - s₁) * w.im / ((w.re - s₁) * (w.re - s₂) + w.im ^ 2) := by
  have hA : 0 < ‖w - s₁‖ := norm_pos_iff.mpr (sub_real_ne_zero s₁ hw)
  have hi := moebius_im_mul (s₁ := s₁) (s₂ := s₂) hw
  have hr := moebius_re_mul (s₁ := s₁) (s₂ := s₂) hw
  have hθ : 0 ≤ arg ((w - s₂) / (w - s₁)) :=
    Complex.arg_nonneg_iff.mpr (im_moebius_pos hw hs).le
  exact moebius_arg_le_aux hA hre hi hr hθ

end

end B0031
