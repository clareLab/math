module

public import SelbergDefinitions.Recovery.MainTermStrip
public import SelbergOrthogonality.Line
public import SelbergOrthogonality.TwistGammaFactor
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def stirLog (h κ c σ t : ℝ) : ℂ :=
  (((h * σ + κ) * Real.log t - h * σ * Real.log c - π * h * t / 2 : ℝ) : ℂ) +
    ((h * t * (Real.log (t / c) - 1) + π / 2 * (h * σ + κ) : ℝ) : ℂ) * Complex.I

def StirlingForm (G : ℂ → ℂ) (h κ c : ℝ) : Prop :=
  ∃ A T C : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ σ ∈ Icc (0 : ℝ) (3 / 2), ∀ t : ℝ, T ≤ t →
    ∃ E : ℂ, ‖E‖ ≤ C / t ∧ G (line σ t) = A * Complex.exp (stirLog h κ c σ t + E)

structure GammaShape (G : ℂ → ℂ) (h κ c : ℝ) : Prop where
  diff : DifferentiableOn ℂ G {s | 0 < s.re}
  ne_zero : ∀ s : ℂ, 0 < s.re → G s ≠ 0
  conj_symm : ∀ s : ℂ, 0 < s.re → G (conj s) = conj (G s)
  stirling : StirlingForm G h κ c

structure MainTermGamma (G : ℂ → ℂ) (h κ cG : ℝ) : Prop extends GammaShape G h κ cG where
  h_gt : 5 / 4 < h
  c_pos : 0 < cG

def mainStrip : Set ℂ := {s | -(9 / 20) < s.re ∧ s.re < 29 / 20}

theorem isOpen_mainStrip : IsOpen mainStrip :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_re)

theorem line_mem_mainStrip {σ : ℝ} (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) (t : ℝ) :
    line σ t ∈ mainStrip := by
  simp only [mainStrip, mem_ofPred_eq, line_re]
  constructor <;> linarith [hσ.1, hσ.2]

theorem zStar_re (s : ℂ) : (zStar s).re = (s.re + 2) * (3 - s.re) + s.im ^ 2 := by
  simp [zStar, Complex.mul_re]; ring

theorem zStar_im (s : ℂ) : (zStar s).im = s.im * (1 - 2 * s.re) := by
  simp [zStar, Complex.mul_im]; ring

theorem zStar_re_pos {s : ℂ} (hs : s ∈ mainStrip) : 0 < (zStar s).re := by
  rw [zStar_re]
  obtain ⟨h1, h2⟩ := hs
  nlinarith [sq_nonneg s.im]

theorem cos_re_eq (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.cos_add_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re]

theorem cos_im_eq (w : ℂ) : (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.cos_add_mul_I]
  simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re]

theorem sin_re_eq (w : ℂ) : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.sin_add_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re]

theorem sin_im_eq (w : ℂ) : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.sin_add_mul_I]
  simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re]

theorem cos_re_pos_of_abs {w : ℂ} (hw : |w.re| < π / 2) : 0 < (Complex.cos w).re := by
  rw [cos_re_eq]
  exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le w.re], by linarith [le_abs_self w.re]⟩)
    (Real.cosh_pos _)

theorem cosBase_arg_re (s : ℂ) : ((π : ℂ) * (s - 1 / 2) / 2).re = π * (s.re - 1 / 2) / 2 := by
  simp [Complex.mul_re]

theorem cosBase_arg_im (s : ℂ) : ((π : ℂ) * (s - 1 / 2) / 2).im = π * s.im / 2 := by
  simp [Complex.mul_im]

theorem abs_cosBase_arg_lt {s : ℂ} (hs : s ∈ mainStrip) :
    |((π : ℂ) * (s - 1 / 2) / 2).re| < π / 2 := by
  rw [cosBase_arg_re, abs_lt]
  obtain ⟨h1, h2⟩ := hs
  constructor <;> nlinarith [pi_pos]

theorem cosBase_re_pos {s : ℂ} (hs : s ∈ mainStrip) : 0 < (cosBase s).re := by
  have h := cos_re_pos_of_abs (abs_cosBase_arg_lt hs)
  simp only [cosBase, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

theorem cos_shift_ne_zero {s : ℂ} (hs : s ∈ mainStrip) : Complex.cos (s - 1 / 2) ≠ 0 := by
  intro h0
  have h : 0 < (Complex.cos (s - 1 / 2)).re := by
    apply cos_re_pos_of_abs
    obtain ⟨h1, h2⟩ := hs
    have hre : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [hre, abs_lt]
    constructor <;> linarith [pi_gt_three]
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem zStar_mem_slitPlane {s : ℂ} (hs : s ∈ mainStrip) : zStar s ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (zStar_re_pos hs))

theorem cosBase_mem_slitPlane {s : ℂ} (hs : s ∈ mainStrip) : cosBase s ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (cosBase_re_pos hs))

theorem cosBase_ne_zero {s : ℂ} (hs : s ∈ mainStrip) : cosBase s ≠ 0 :=
  Complex.slitPlane_ne_zero (cosBase_mem_slitPlane hs)

theorem zStar_ne_zero {s : ℂ} (hs : s ∈ mainStrip) : zStar s ≠ 0 :=
  Complex.slitPlane_ne_zero (zStar_mem_slitPlane hs)

theorem signB_differentiableAt (ς : ℝ) {s : ℂ} (hs : s ∈ mainStrip) :
    DifferentiableAt ℂ (signB ς) s := by
  unfold signB
  by_cases hς : ς = 1
  · simp only [hς, ite_true]; exact differentiableAt_const _
  · simp only [hς, ite_false]
    exact (Complex.differentiableAt_tan.mpr (cos_shift_ne_zero hs)).comp s
      ((differentiableAt_id).sub (differentiableAt_const _))

theorem mainH_differentiableAt (h κ τ ς : ℝ) {s : ℂ} (hs : s ∈ mainStrip) :
    DifferentiableAt ℂ (mainH h κ τ (fun _ => 1) (signB ς)) s := by
  unfold mainH
  have hz : DifferentiableAt ℂ zStar s := by unfold zStar; fun_prop
  have hc : DifferentiableAt ℂ cosBase s := by unfold cosBase; fun_prop
  have h1 : DifferentiableAt ℂ (fun s => zStar s ^ (((h + κ - mainNu h τ) / 2 : ℝ) : ℂ)) s :=
    hz.cpow (differentiableAt_const _) (zStar_mem_slitPlane hs)
  have h2 : DifferentiableAt ℂ (fun s => cosBase s ^ (h : ℂ)) s :=
    hc.cpow (differentiableAt_const _) (cosBase_mem_slitPlane hs)
  have h3 : cosBase s ^ (h : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (cosBase_ne_zero hs))
  exact ((h1.div h2 h3).mul (differentiableAt_const _)).mul (signB_differentiableAt ς hs)

theorem mainH_differentiableOn {h κ τ ς : ℝ} :
    DifferentiableOn ℂ (mainH h κ τ (fun _ => 1) (signB ς)) mainStrip :=
  fun _ hs => (mainH_differentiableAt h κ τ ς hs).differentiableWithinAt

theorem mainH_continuousOn {h κ τ ς : ℝ} :
    ContinuousOn (mainH h κ τ (fun _ => 1) (signB ς)) mainStrip :=
  mainH_differentiableOn.continuousOn

theorem mainH_reflect {h κ τ ς : ℝ} (hς : ς = 1 ∨ ς = -1) {s : ℂ} (_hs : s ∈ mainStrip) :
    mainH h κ τ (fun _ => 1) (signB ς) (1 - s) = ς * mainH h κ τ (fun _ => 1) (signB ς) s := by
  have hz : zStar (1 - s) = zStar s := by unfold zStar; ring
  have hc : cosBase (1 - s) = cosBase s := by
    unfold cosBase
    rw [show (π : ℂ) * (1 - s - 1 / 2) / 2 = -((π : ℂ) * (s - 1 / 2) / 2) by ring, Complex.cos_neg]
  unfold mainH
  rw [hz, hc]
  rcases hς with h1 | h1
  · subst h1; simp [signB]
  · subst h1
    have hb : signB (-1) (1 - s) = -signB (-1) s := by
      unfold signB
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), show (1 : ℂ) - s - 1 / 2 = -(s - 1 / 2) by ring,
        Complex.tan_neg]
    rw [hb]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, neg_mul, one_mul]

theorem cpow_conj_real {x : ℂ} (hx : x ∈ Complex.slitPlane) (p : ℝ) :
    (conj x) ^ (p : ℂ) = conj (x ^ (p : ℂ)) := by
  have h := Complex.cpow_conj x (p : ℂ) (Complex.mem_slitPlane_iff_arg.mp hx).1
  rw [Complex.conj_ofReal] at h
  rw [h, Complex.conj_conj]

theorem mainH_conj {h κ τ ς : ℝ} {s : ℂ} (hs : s ∈ mainStrip) :
    mainH h κ τ (fun _ => 1) (signB ς) (conj s) = conj (mainH h κ τ (fun _ => 1) (signB ς) s) := by
  have hz : zStar (conj s) = conj (zStar s) := by
    apply Complex.ext <;> simp [zStar, Complex.mul_re, Complex.mul_im]
  have hw : (π : ℂ) * (conj s - 1 / 2) / 2 = conj ((π : ℂ) * (s - 1 / 2) / 2) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring
  have hc : cosBase (conj s) = conj (cosBase s) := by
    unfold cosBase
    rw [hw, Complex.cos_conj]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hb : signB ς (conj s) = conj (signB ς s) := by
    unfold signB
    split_ifs
    · simp
    · rw [show conj s - 1 / 2 = conj (s - 1 / 2) by apply Complex.ext <;> simp, Complex.tan_conj]
  unfold mainH
  rw [hz, hc, hb, cpow_conj_real (zStar_mem_slitPlane hs), cpow_conj_real (cosBase_mem_slitPlane hs)]
  simp [map_div₀]

end Selberg
