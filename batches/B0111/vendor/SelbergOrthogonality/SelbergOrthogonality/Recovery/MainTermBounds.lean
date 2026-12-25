module

public import SelbergOrthogonality.Recovery.MainTermStrip

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

theorem rpow_le_add_of_mem {r a b p : ℝ} (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) :
    r ^ p ≤ a ^ p + b ^ p := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (ha.le.trans har) hrb hp).trans (le_add_of_nonneg_left (by positivity))
  · exact (Real.rpow_le_rpow_of_nonpos ha har hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))

theorem inv_add_le_rpow_of_mem {r a b p : ℝ} (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) :
    (a ^ (-p) + b ^ (-p))⁻¹ ≤ r ^ p := by
  have hr : 0 < r := ha.trans_le har
  have h := rpow_le_add_of_mem (p := -p) ha har hrb
  rw [Real.rpow_neg hr.le] at h
  have hpos : 0 < (r ^ p)⁻¹ := by positivity
  calc (a ^ (-p) + b ^ (-p))⁻¹ ≤ ((r ^ p)⁻¹)⁻¹ := inv_anti₀ hpos h
    _ = r ^ p := inv_inv _

theorem rpow_ge_of_one_le {X Y e E : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (he : |e| ≤ E) :
    Y ^ (-E) ≤ X ^ e := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hY0]
  apply Real.exp_le_exp.mpr
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlXY : Real.log X ≤ Real.log Y := Real.log_le_log hX0 hXY
  have h1 : -(|e| * Real.log X) ≤ Real.log X * e := by
    have := neg_abs_le e
    nlinarith
  have h2 : |e| * Real.log X ≤ E * Real.log Y := by
    apply mul_le_mul he hlXY hlX ((abs_nonneg e).trans he)
  linarith

theorem rpow_le_of_one_le {X Y e E : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (he : |e| ≤ E) :
    X ^ e ≤ Y ^ E := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hY0]
  apply Real.exp_le_exp.mpr
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlXY : Real.log X ≤ Real.log Y := Real.log_le_log hX0 hXY
  have h1 : Real.log X * e ≤ |e| * Real.log X := by
    have := le_abs_self e
    nlinarith
  have h2 : |e| * Real.log X ≤ E * Real.log Y := by
    apply mul_le_mul he hlXY hlX ((abs_nonneg e).trans he)
  linarith

theorem conj_line (σ t : ℝ) : conj (line σ t) = line σ (-t) := by
  apply Complex.ext <;> simp [line]

theorem cosh_ge_half_exp (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|y|)
  linarith

theorem cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|y|) ≤ Real.exp |y| := Real.exp_le_exp.mpr (by linarith [abs_nonneg y])
  linarith

theorem abs_sinh_le_cosh (y : ℝ) : |Real.sinh y| ≤ Real.cosh y := by
  rw [abs_le, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]

theorem norm_cos_le_two_cosh (w : ℂ) : ‖Complex.cos w‖ ≤ 2 * Real.cosh w.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [cos_re_eq, cos_im_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have h1 := Real.abs_cos_le_one w.re
  have h2 := Real.abs_sin_le_one w.re
  have h3 := abs_sinh_le_cosh w.im
  have h4 := Real.cosh_pos w.im
  nlinarith [abs_nonneg (Real.cos w.re), abs_nonneg (Real.sin w.re), abs_nonneg (Real.sinh w.im)]

theorem norm_sin_le_two_cosh (w : ℂ) : ‖Complex.sin w‖ ≤ 2 * Real.cosh w.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sin_re_eq, sin_im_eq, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have h1 := Real.abs_cos_le_one w.re
  have h2 := Real.abs_sin_le_one w.re
  have h3 := abs_sinh_le_cosh w.im
  have h4 := Real.cosh_pos w.im
  nlinarith [abs_nonneg (Real.cos w.re), abs_nonneg (Real.sin w.re), abs_nonneg (Real.sinh w.im)]

theorem cos_ge_of_abs_le {x a : ℝ} (ha : a ≤ π) (hx : |x| ≤ a) : Real.cos a ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) ha hx

def cosConst : ℝ := Real.cos (9 * π / 20)

theorem cosConst_pos : 0 < cosConst :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

theorem zStar_norm_bounds {σ : ℝ} (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) (t : ℝ) :
    (1 + |t|) ^ 2 / 2 ≤ ‖zStar (line σ t)‖ ∧ ‖zStar (line σ t)‖ ≤ 7 * (1 + |t|) ^ 2 := by
  have hre := zStar_re (line σ t)
  have him := zStar_im (line σ t)
  simp only [line_re, line_im] at hre him
  obtain ⟨h1, h2⟩ := hσ
  have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [hre, ← ht2]
    nlinarith [abs_nonneg t, mul_nonneg (show 0 ≤ σ + 2 / 5 by linarith) (show 0 ≤ 7 / 5 - σ by linarith),
      sq_nonneg (|t| - 1)]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him, abs_mul]
    have hre_nonneg : 0 ≤ (σ + 2) * (3 - σ) + t ^ 2 := by nlinarith [sq_nonneg t]
    rw [abs_of_nonneg hre_nonneg]
    have : |1 - 2 * σ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    rw [← ht2]
    nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left this (abs_nonneg t), sq_nonneg (σ - 1 / 2)]

theorem cosBase_norm_bounds {σ : ℝ} (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) (t : ℝ) :
    cosConst * Real.exp (π * |t| / 2) ≤ ‖cosBase (line σ t)‖ ∧
      ‖cosBase (line σ t)‖ ≤ 4 * Real.exp (π * |t| / 2) := by
  have hre := cosBase_arg_re (line σ t)
  have him := cosBase_arg_im (line σ t)
  simp only [line_re, line_im] at hre him
  set w := (π : ℂ) * (line σ t - 1 / 2) / 2 with hw
  have hy : |w.im| = π * |t| / 2 := by
    rw [him, abs_div, abs_mul, abs_of_pos pi_pos, abs_two]
  obtain ⟨h1, h2⟩ := hσ
  have hx : |w.re| ≤ 9 * π / 20 := by
    rw [hre, abs_le]; constructor <;> nlinarith [pi_pos]
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    have : (cosBase (line σ t)).re = 2 * (Complex.cos w).re := by
      simp [cosBase, Complex.mul_re, hw]
    rw [this, cos_re_eq]
    have hc := cos_ge_of_abs_le (by nlinarith [pi_pos]) hx
    have hch := cosh_ge_half_exp w.im
    rw [hy] at hch
    have hc0 := cosConst_pos
    unfold cosConst at hc0 ⊢
    nlinarith [Real.exp_pos (π * |t| / 2)]
  · have : ‖cosBase (line σ t)‖ = 2 * ‖Complex.cos w‖ := by
      simp [cosBase, hw]
    rw [this]
    have := norm_cos_le_two_cosh w
    have h2' := cosh_le_exp_abs w.im
    rw [hy] at h2'
    linarith

def tanConst : ℝ := 2 / Real.cos (9 / 10)

theorem cos_nine_tenths_pos : 0 < Real.cos (9 / 10) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩

theorem signB_norm_le (ς : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) (t : ℝ) :
    ‖signB ς (line σ t)‖ ≤ tanConst := by
  have hc := cos_nine_tenths_pos
  have hc1 : Real.cos (9 / 10) ≤ 1 := Real.cos_le_one _
  unfold signB
  split_ifs
  · rw [norm_one]; unfold tanConst; rw [le_div_iff₀ hc]; linarith
  · set w := line σ t - 1 / 2 with hw
    have hwre : w.re = σ - 1 / 2 := by simp [hw]
    have hwim : w.im = t := by simp [hw]
    have hx : |w.re| ≤ 9 / 10 := by
      rw [hwre, abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have hcos : Real.cos (9 / 10) * Real.cosh w.im ≤ ‖Complex.cos w‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [cos_re_eq]
      exact mul_le_mul_of_nonneg_right (cos_ge_of_abs_le (by linarith [pi_gt_three]) hx)
        (Real.cosh_pos _).le
    have hcpos : 0 < Real.cos (9 / 10) * Real.cosh w.im := mul_pos hc (Real.cosh_pos _)
    rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_iff₀ (hcpos.trans_le hcos)]
    have hs := norm_sin_le_two_cosh w
    unfold tanConst
    calc ‖Complex.sin w‖ ≤ 2 * Real.cosh w.im := hs
      _ = 2 / Real.cos (9 / 10) * (Real.cos (9 / 10) * Real.cosh w.im) := by field_simp
      _ ≤ 2 / Real.cos (9 / 10) * ‖Complex.cos w‖ := by gcongr

theorem mainH_norm_eq (h κ τ ς : ℝ) (s : ℂ) :
    ‖mainH h κ τ (fun _ => 1) (signB ς) s‖ =
      ‖zStar s‖ ^ ((h + κ - mainNu h τ) / 2) / ‖cosBase s‖ ^ h * ‖signB ς s‖ := by
  simp only [mainH, norm_mul, norm_div, Complex.norm_cpow_real, mul_one]

theorem one_add_sq_rpow (t p : ℝ) : ((1 + |t|) ^ 2) ^ p = (1 + |t|) ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem mainH_norm_upper (h κ τ ς : ℝ) (hh : 0 < h) : ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5), ∀ t : ℝ,
      ‖mainH h κ τ (fun _ => 1) (signB ς) (line σ t)‖ ≤
        C * (1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2)) := by
  set p := (h + κ - mainNu h τ) / 2 with hp
  refine ⟨((1 / 2 : ℝ) ^ p + 7 ^ p) / cosConst ^ h * tanConst,
    by have := cosConst_pos; have : 0 < tanConst := div_pos two_pos cos_nine_tenths_pos; positivity,
    fun σ hσ t => ?_⟩
  rw [mainH_norm_eq, ← hp]
  obtain ⟨hz1, hz2⟩ := zStar_norm_bounds hσ t
  obtain ⟨hc1, hc2⟩ := cosBase_norm_bounds hσ t
  have hX : 0 < (1 + |t|) ^ 2 := by positivity
  set r := ‖zStar (line σ t)‖ / (1 + |t|) ^ 2 with hr
  have hr1 : 1 / 2 ≤ r := by rw [hr, le_div_iff₀ hX]; linarith
  have hr2 : r ≤ 7 := by rw [hr, div_le_iff₀ hX]; linarith
  have hzeq : ‖zStar (line σ t)‖ = (1 + |t|) ^ 2 * r := by rw [hr]; field_simp
  have hzp : ‖zStar (line σ t)‖ ^ p ≤ (1 + |t|) ^ (2 * p) * ((1 / 2 : ℝ) ^ p + 7 ^ p) := by
    rw [hzeq, Real.mul_rpow hX.le (by linarith), one_add_sq_rpow]
    exact mul_le_mul_of_nonneg_left (rpow_le_add_of_mem (by norm_num) hr1 hr2) (by positivity)
  have hcp : cosConst ^ h * Real.exp (π * h * |t| / 2) ≤ ‖cosBase (line σ t)‖ ^ h := by
    have := cosConst_pos
    calc cosConst ^ h * Real.exp (π * h * |t| / 2) = (cosConst * Real.exp (π * |t| / 2)) ^ h := by
          rw [Real.mul_rpow this.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hc1 hh.le
  have hb := signB_norm_le ς hσ t
  have hcpos : 0 < cosConst ^ h * Real.exp (π * h * |t| / 2) := by
    have := cosConst_pos; positivity
  have h2p : 2 * p = h + κ - mainNu h τ := by rw [hp]; ring
  rw [← h2p]
  calc ‖zStar (line σ t)‖ ^ p / ‖cosBase (line σ t)‖ ^ h * ‖signB ς (line σ t)‖
      ≤ (1 + |t|) ^ (2 * p) * ((1 / 2 : ℝ) ^ p + 7 ^ p) /
          (cosConst ^ h * Real.exp (π * h * |t| / 2)) * tanConst := by
        gcongr
    _ = ((1 / 2 : ℝ) ^ p + 7 ^ p) / cosConst ^ h * tanConst * (1 + |t|) ^ (2 * p) *
          Real.exp (-(π * h * |t| / 2)) := by
        rw [Real.exp_neg]; field_simp

theorem mainH_norm_lower (h κ τ : ℝ) (hh : 0 < h) : ∃ c : ℝ, 0 < c ∧
    ∀ σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5), ∀ t : ℝ,
      c * (1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2)) ≤
        ‖mainH h κ τ (fun _ => 1) (signB 1) (line σ t)‖ := by
  set p := (h + κ - mainNu h τ) / 2 with hp
  refine ⟨((1 / 2 : ℝ) ^ (-p) + 7 ^ (-p))⁻¹ / 4 ^ h, by positivity, fun σ hσ t => ?_⟩
  rw [mainH_norm_eq, ← hp]
  obtain ⟨hz1, hz2⟩ := zStar_norm_bounds hσ t
  obtain ⟨hc1, hc2⟩ := cosBase_norm_bounds hσ t
  have hX : 0 < (1 + |t|) ^ 2 := by positivity
  set r := ‖zStar (line σ t)‖ / (1 + |t|) ^ 2 with hr
  have hr1 : 1 / 2 ≤ r := by rw [hr, le_div_iff₀ hX]; linarith
  have hr2 : r ≤ 7 := by rw [hr, div_le_iff₀ hX]; linarith
  have hzeq : ‖zStar (line σ t)‖ = (1 + |t|) ^ 2 * r := by rw [hr]; field_simp
  have hzp : (1 + |t|) ^ (2 * p) * ((1 / 2 : ℝ) ^ (-p) + 7 ^ (-p))⁻¹ ≤ ‖zStar (line σ t)‖ ^ p := by
    rw [hzeq, Real.mul_rpow hX.le (by linarith), one_add_sq_rpow]
    exact mul_le_mul_of_nonneg_left (inv_add_le_rpow_of_mem (by norm_num) hr1 hr2) (by positivity)
  have hcp : ‖cosBase (line σ t)‖ ^ h ≤ 4 ^ h * Real.exp (π * h * |t| / 2) := by
    calc ‖cosBase (line σ t)‖ ^ h ≤ (4 * Real.exp (π * |t| / 2)) ^ h :=
          Real.rpow_le_rpow (norm_nonneg _) hc2 hh.le
      _ = 4 ^ h * Real.exp (π * h * |t| / 2) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hb : ‖signB 1 (line σ t)‖ = 1 := by simp [signB]
  have hcpos : 0 < ‖cosBase (line σ t)‖ ^ h := by
    have := cosConst_pos
    have : 0 < ‖cosBase (line σ t)‖ := lt_of_lt_of_le (by positivity) hc1
    positivity
  have h2p : 2 * p = h + κ - mainNu h τ := by rw [hp]; ring
  rw [← h2p, hb, mul_one]
  rw [le_div_iff₀ hcpos]
  calc ((1 / 2 : ℝ) ^ (-p) + 7 ^ (-p))⁻¹ / 4 ^ h * (1 + |t|) ^ (2 * p) *
        Real.exp (-(π * h * |t| / 2)) * ‖cosBase (line σ t)‖ ^ h
      ≤ ((1 / 2 : ℝ) ^ (-p) + 7 ^ (-p))⁻¹ / 4 ^ h * (1 + |t|) ^ (2 * p) *
        Real.exp (-(π * h * |t| / 2)) * (4 ^ h * Real.exp (π * h * |t| / 2)) := by gcongr
    _ = (1 + |t|) ^ (2 * p) * ((1 / 2 : ℝ) ^ (-p) + 7 ^ (-p))⁻¹ := by
        rw [Real.exp_neg]; field_simp
    _ ≤ _ := hzp

end Selberg
