module

public import SelbergOrthogonality.GapTwo.Rotate
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology Asymptotics

namespace Selberg.GapTwo

def Phase.lowexp (f : Phase) : ℝ := if h : f.support.Nonempty then f.support.min' h else 0

def Phase.mass (f : Phase) : ℝ := f.sum fun _ c => |c|

def fC (f : Phase) (z : ℂ) : ℂ := f.sum fun e c => (c : ℂ) * z ^ (e : ℂ)

def uX (f : Phase) (X : ℝ) (z : ℂ) : ℂ := -(z ^ (f.lexp : ℂ)) / X - 2 * π * I * fC f z

def EC (f : Phase) (X : ℝ) (z : ℂ) : ℂ := cexp (uX f X z)

def MX (f : Phase) (X : ℝ) (w : ℂ) : ℂ := mellin (fun y : ℝ => EC f X y - 1) w

theorem norm_exp_sub_one_le' (u : ℂ) : ‖cexp u - 1‖ ≤ 2 * Real.exp (max u.re 0) * ‖u‖ := by
  have h1 : 1 ≤ Real.exp (max u.re 0) := Real.one_le_exp (le_max_right _ _)
  rcases le_or_gt ‖u‖ 1 with h | h
  · calc ‖cexp u - 1‖ ≤ 2 * ‖u‖ := Complex.norm_exp_sub_one_le h
      _ ≤ 2 * Real.exp (max u.re 0) * ‖u‖ := by nlinarith [norm_nonneg u]
  · calc ‖cexp u - 1‖ ≤ ‖cexp u‖ + 1 := by simpa using norm_sub_le (cexp u) 1
      _ = Real.exp u.re + 1 := by rw [Complex.norm_exp]
      _ ≤ Real.exp (max u.re 0) + Real.exp (max u.re 0) :=
          add_le_add (Real.exp_le_exp.mpr (le_max_left _ _)) h1
      _ ≤ 2 * Real.exp (max u.re 0) * ‖u‖ := by nlinarith [Real.exp_pos (max u.re 0)]

theorem Phase.Good.lexp_mem {d : ℝ} {f : Phase} (hf : f.Good d) : f.lexp ∈ f.support := by
  unfold Phase.lexp
  rw [dite_eq_left hf.1]
  exact Finset.max'_mem _ _

theorem Phase.Good.lexp_pos {d : ℝ} {f : Phase} (hf : f.Good d) : 0 < f.lexp :=
  hf.2.2.2 _ hf.lexp_mem

theorem Phase.Good.mem_bounds {d : ℝ} {f : Phase} (hf : f.Good d) {e : ℝ} (he : e ∈ f.support) :
    f.lowexp ≤ e ∧ e ≤ f.lexp := by
  unfold Phase.lowexp Phase.lexp
  rw [dite_eq_left hf.1, dite_eq_left hf.1]
  exact ⟨Finset.min'_le _ _ he, Finset.le_max' _ _ he⟩

theorem Phase.Good.lowexp_pos {d : ℝ} {f : Phase} (hf : f.Good d) : 0 < f.lowexp := by
  have hm : f.lowexp ∈ f.support := by
    unfold Phase.lowexp; rw [dite_eq_left hf.1]; exact Finset.min'_mem _ _
  exact hf.2.2.2 _ hm

theorem Phase.Good.lowexp_le_lexp {d : ℝ} {f : Phase} (hf : f.Good d) : f.lowexp ≤ f.lexp := by
  have hm : f.lowexp ∈ f.support := by
    unfold Phase.lowexp; rw [dite_eq_left hf.1]; exact Finset.min'_mem _ _
  exact (hf.mem_bounds hm).2

theorem Phase.mass_nonneg (f : Phase) : 0 ≤ f.mass :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem fC_ofReal (f : Phase) {y : ℝ} (hy : 0 ≤ y) : fC f y = (f.eval y : ℂ) := by
  unfold fC Phase.eval Finsupp.sum
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.ofReal_cpow hy]

theorem norm_fC_le {d : ℝ} {f : Phase} (hf : f.Good d) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fC f z‖ ≤ f.mass * ‖z‖ ^ f.lowexp := by
  unfold fC Phase.mass Finsupp.sum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_real]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) hz hf.lowexp_pos.le
    (hf.mem_bounds he).1

theorem norm_uX_le {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 1 ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖uX f X z‖ ≤ (1 + 2 * π * f.mass) * ‖z‖ ^ f.lowexp := by
  unfold uX
  have h1 : ‖z ^ (f.lexp : ℂ)‖ ≤ ‖z‖ ^ f.lowexp := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) hz hf.lowexp_pos.le
      hf.lowexp_le_lexp
  have hX0 : 0 < X := by linarith
  calc ‖-z ^ (f.lexp : ℂ) / X - 2 * π * I * fC f z‖
      ≤ ‖-z ^ (f.lexp : ℂ) / X‖ + ‖2 * π * I * fC f z‖ := norm_sub_le _ _
    _ ≤ ‖z‖ ^ f.lowexp + 2 * π * (f.mass * ‖z‖ ^ f.lowexp) := by
        gcongr
        · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
          exact (div_le_self (norm_nonneg _) hX).trans h1
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (norm_fC_le hf hz) (by positivity)
    _ = (1 + 2 * π * f.mass) * ‖z‖ ^ f.lowexp := by ring

theorem uX_re_ofReal (f : Phase) (X : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (uX f X y).re = -(y ^ f.lexp) / X := by
  unfold uX
  rw [fC_ofReal f hy, ← Complex.ofReal_cpow hy]
  simp [Complex.div_re]
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  · field_simp

theorem norm_EC_ofReal_le (f : Phase) {X : ℝ} (hX : 0 < X) {y : ℝ} (hy : 0 ≤ y) :
    ‖EC f X y‖ ≤ 1 := by
  unfold EC
  rw [Complex.norm_exp, uX_re_ofReal f X hy, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hy _)) hX.le

theorem norm_EC_sub_one_ofReal {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 1 ≤ X) {y : ℝ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖EC f X y - 1‖ ≤ 2 * (1 + 2 * π * f.mass) * y ^ f.lowexp := by
  unfold EC
  have hre : (uX f X y).re ≤ 0 := by
    rw [uX_re_ofReal f X hy]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hy _)) (by linarith)
  have hn : ‖(y : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]; exact hy1
  have hu := norm_uX_le hf hX hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] at hu
  calc ‖cexp (uX f X y) - 1‖ ≤ 2 * Real.exp (max (uX f X y).re 0) * ‖uX f X y‖ :=
        norm_exp_sub_one_le' _
    _ = 2 * ‖uX f X y‖ := by rw [max_eq_right hre, Real.exp_zero, mul_one]
    _ ≤ 2 * ((1 + 2 * π * f.mass) * y ^ f.lowexp) := by gcongr
    _ = _ := by ring

def psiX (f : Phase) (X : ℝ) : ℝ := min 1 (1 / (2 * f.lexp * (1 + 8 * π * f.mass * X)))

theorem psiX_pos {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) : 0 < psiX f X := by
  have := hf.lexp_pos
  have := f.mass_nonneg
  unfold psiX
  exact lt_min one_pos (by positivity)

theorem ray_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (ψ : ℝ) : ‖(ρ : ℂ) * cexp (ψ * I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ]

theorem ray_arg {ρ : ℝ} (hρ : 0 < ρ) {ψ : ℝ} (hψ : ψ ∈ Ioc (-π) π) :
    arg ((ρ : ℂ) * cexp (ψ * I)) = ψ := by
  rw [Complex.arg_real_mul _ hρ, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hψ]

theorem ray_cpow_re {ρ : ℝ} (hρ : 0 < ρ) {ψ : ℝ} (hψ : ψ ∈ Ioc (-π) π) (e : ℝ) :
    (((ρ : ℂ) * cexp (ψ * I)) ^ (e : ℂ)).re = ρ ^ e * Real.cos (ψ * e) := by
  rw [Complex.cpow_ofReal_re, ray_norm hρ.le, ray_arg hρ hψ]

theorem ray_cpow_im {ρ : ℝ} (hρ : 0 < ρ) {ψ : ℝ} (hψ : ψ ∈ Ioc (-π) π) (e : ℝ) :
    (((ρ : ℂ) * cexp (ψ * I)) ^ (e : ℂ)).im = ρ ^ e * Real.sin (ψ * e) := by
  rw [Complex.cpow_ofReal_im, ray_norm hρ.le, ray_arg hρ hψ]

theorem psiX_mem_Ioc {f : Phase} {X ψ : ℝ} (hψ : |ψ| ≤ psiX f X) : ψ ∈ Ioc (-π) π := by
  have h1 : |ψ| ≤ 1 := hψ.trans (min_le_left _ _)
  have := Real.two_le_pi
  rw [abs_le] at h1
  exact ⟨by linarith, by linarith⟩

theorem uX_re_ray {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {ρ ψ : ℝ}
    (hρ : 0 < ρ) (hψ : |ψ| ≤ psiX f X) :
    (uX f X ((ρ : ℂ) * cexp (ψ * I))).re ≤ -(ρ ^ f.lexp) / (2 * X) + 1 / (4 * X) := by
  have hψπ := psiX_mem_Ioc hψ
  have hκ := hf.lexp_pos
  have hm := f.mass_nonneg
  have hre : (uX f X ((ρ : ℂ) * cexp (ψ * I))).re =
      -(ρ ^ f.lexp * Real.cos (ψ * f.lexp)) / X +
        2 * π * ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (ψ * e)) := by
    unfold uX fC Finsupp.sum
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
      Complex.im_sum, ray_cpow_re hρ hψπ, ray_cpow_im hρ hψπ, mul_zero, zero_mul, sub_zero,
      Complex.mul_im, add_zero, mul_one, Complex.re_ofNat, Complex.im_ofNat]
    rw [Finset.mul_sum]
    ring_nf
  set κ := f.lexp
  set m := f.mass
  rw [hre]
  have hψ2 : |ψ| ≤ 1 / (2 * κ * (1 + 8 * π * m * X)) := hψ.trans (min_le_right _ _)
  have hden : 0 < 2 * κ * (1 + 8 * π * m * X) := by positivity
  have hψκ : |ψ| * κ ≤ 1 / 2 := by
    have : |ψ| * (2 * κ * (1 + 8 * π * m * X)) ≤ 1 := by
      rwa [le_div_iff₀ hden] at hψ2
    nlinarith [abs_nonneg ψ, mul_nonneg (mul_nonneg (abs_nonneg ψ) hκ.le)
      (by positivity : (0:ℝ) ≤ 8 * π * m * X)]
  have hsmall : 2 * π * m * κ * |ψ| ≤ 1 / (8 * X) := by
    have h1 : |ψ| * (2 * κ * (1 + 8 * π * m * X)) ≤ 1 := by
      rwa [le_div_iff₀ hden] at hψ2
    rw [le_div_iff₀ (by positivity)]
    have : π * m * X * (|ψ| * κ) * 16 ≤ 1 := by
      nlinarith [abs_nonneg ψ, mul_nonneg (abs_nonneg ψ) hκ.le, Real.pi_pos]
    nlinarith
  have hcos : 3 / 4 ≤ Real.cos (ψ * κ) := by
    have := Real.one_sub_sq_div_two_le_cos (x := ψ * κ)
    have hsq : (ψ * κ) ^ 2 ≤ 1 / 4 := by
      rw [show (ψ * κ) ^ 2 = (|ψ| * κ) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
      nlinarith [abs_nonneg ψ, mul_nonneg (abs_nonneg ψ) hκ.le]
    linarith
  set A := ρ ^ κ
  have hA : 0 ≤ A := Real.rpow_nonneg hρ.le _
  have hS : ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (ψ * e)) ≤ m * (A + 1) * (κ * |ψ|) := by
    unfold m Phase.mass Finsupp.sum
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    have hb := hf.mem_bounds he
    have he0 : 0 < e := hf.2.2.2 e he
    have hpow : ρ ^ e ≤ A + 1 := by
      rcases le_or_gt ρ 1 with h1 | h1
      · have := Real.rpow_le_one hρ.le h1 he0.le
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h1.le hb.2
        linarith
    have hsin : |Real.sin (ψ * e)| ≤ κ * |ψ| := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos he0]
      nlinarith [abs_nonneg ψ]
    calc f e * (ρ ^ e * Real.sin (ψ * e)) ≤ |f e * (ρ ^ e * Real.sin (ψ * e))| := le_abs_self _
      _ = |f e| * (ρ ^ e * |Real.sin (ψ * e)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ.le _)]
      _ ≤ |f e| * ((A + 1) * (κ * |ψ|)) := by
          gcongr
      _ = |f e| * (A + 1) * (κ * |ψ|) := by ring
  have key : -(A * Real.cos (ψ * κ)) / X + 2 * π * ∑ e ∈ f.support, f e * (ρ ^ e *
      Real.sin (ψ * e)) ≤ -(3 / 4 * A) / X + (A + 1) / (8 * X) := by
    have h1 : -(A * Real.cos (ψ * κ)) / X ≤ -(3 / 4 * A) / X :=
      div_le_div_of_nonneg_right (by nlinarith) hX.le
    have h2 : 2 * π * ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (ψ * e)) ≤ (A + 1) / (8 * X) := by
      calc 2 * π * ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (ψ * e))
          ≤ 2 * π * (m * (A + 1) * (κ * |ψ|)) := by gcongr
        _ = (A + 1) * (2 * π * m * κ * |ψ|) := by ring
        _ ≤ (A + 1) * (1 / (8 * X)) := by gcongr
        _ = (A + 1) / (8 * X) := by ring
    linarith
  refine key.trans (le_of_eq_of_le ?_ ((div_le_div_of_nonneg_right
    (show -5 * A + 1 ≤ -4 * A + 2 by linarith) (by positivity : (0:ℝ) ≤ 8 * X)).trans_eq ?_))
  · field_simp
    ring
  · field_simp
    ring

theorem norm_uX_le' {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖uX f X z‖ ≤ (1 / X + 2 * π * f.mass) * ‖z‖ ^ f.lowexp := by
  unfold uX
  have h1 : ‖z ^ (f.lexp : ℂ)‖ ≤ ‖z‖ ^ f.lowexp := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) hz hf.lowexp_pos.le
      hf.lowexp_le_lexp
  calc ‖-z ^ (f.lexp : ℂ) / X - 2 * π * I * fC f z‖
      ≤ ‖-z ^ (f.lexp : ℂ) / X‖ + ‖2 * π * I * fC f z‖ := norm_sub_le _ _
    _ ≤ ‖z‖ ^ f.lowexp / X + 2 * π * (f.mass * ‖z‖ ^ f.lowexp) := by
        gcongr
        · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
          exact div_le_div_of_nonneg_right h1 hX.le
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (norm_fC_le hf hz) (by positivity)
    _ = (1 / X + 2 * π * f.mass) * ‖z‖ ^ f.lowexp := by ring

theorem norm_EC_ray_le {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {ρ ψ : ℝ}
    (hρ : 0 < ρ) (hψ : |ψ| ≤ psiX f X) :
    ‖EC f X ((ρ : ℂ) * cexp (ψ * I))‖ ≤ Real.exp (1 / (4 * X)) := by
  unfold EC
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((uX_re_ray hf hX hρ hψ).trans ?_)
  have : 0 ≤ ρ ^ f.lexp / (2 * X) := by positivity
  rw [neg_div]
  linarith

theorem norm_EC_ray_sub_one {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {ρ ψ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : |ψ| ≤ psiX f X) :
    ‖EC f X ((ρ : ℂ) * cexp (ψ * I)) - 1‖ ≤
      2 * Real.exp (1 / (4 * X)) * (1 / X + 2 * π * f.mass) * ρ ^ f.lowexp := by
  unfold EC
  have hre := uX_re_ray hf hX hρ hψ
  have hmax : max (uX f X ((ρ : ℂ) * cexp (ψ * I))).re 0 ≤ 1 / (4 * X) := by
    refine max_le (hre.trans ?_) (by positivity)
    have : 0 ≤ ρ ^ f.lexp / (2 * X) := by positivity
    rw [neg_div]
    linarith
  have hu := norm_uX_le' hf hX (z := (ρ : ℂ) * cexp (ψ * I)) (by rw [ray_norm hρ.le]; exact hρ1)
  rw [ray_norm hρ.le] at hu
  calc ‖cexp (uX f X ((ρ : ℂ) * cexp (ψ * I))) - 1‖
      ≤ 2 * Real.exp (max (uX f X ((ρ : ℂ) * cexp (ψ * I))).re 0) *
          ‖uX f X ((ρ : ℂ) * cexp (ψ * I))‖ := norm_exp_sub_one_le' _
    _ ≤ 2 * Real.exp (1 / (4 * X)) * ((1 / X + 2 * π * f.mass) * ρ ^ f.lowexp) := by
        gcongr
    _ = _ := by ring

theorem small_rpow {p C ε : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → C * ρ ^ p ≤ ε := by
  refine ⟨(ε / (C + 1)) ^ (1 / p), by positivity, fun ρ hρ hρr => ?_⟩
  have h1 : ρ ^ p ≤ ε / (C + 1) := by
    calc ρ ^ p ≤ ((ε / (C + 1)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hρ.le hρr hp.le
      _ = ε / (C + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  calc C * ρ ^ p ≤ (C + 1) * (ε / (C + 1)) := by
        gcongr
        · linarith
    _ = ε := by field_simp

theorem large_rpow {p C ε : ℝ} (hp : p < 0) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R > 0, ∀ ρ : ℝ, R ≤ ρ → C * ρ ^ p ≤ ε := by
  obtain ⟨r, hr, hr'⟩ := small_rpow (p := -p) (by linarith) hC hε
  refine ⟨r⁻¹, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := (inv_pos.mpr hr).trans_le hρ
  have := hr' ρ⁻¹ (inv_pos.mpr hρ0) (by rw [inv_le_comm₀ hρ0 hr]; exact hρ)
  rwa [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le, neg_neg] at this

theorem mconv_of_bounds {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) {a A B : ℝ} (_ha : 0 < a)
    (h0 : ∀ ρ, 0 < ρ → ρ ≤ 1 → ‖g ρ‖ ≤ A * ρ ^ a) (h1 : ∀ ρ, 1 ≤ ρ → ‖g ρ‖ ≤ B)
    {w : ℂ} (hw : -a < w.re) (hw' : w.re < 0) : MellinConvergent g w := by
  refine mellinConvergent_of_isBigO_rpow (a := 0) (b := -a)
    (hg.locallyIntegrableOn measurableSet_Ioi) ?_ (by simpa using hw') ?_ hw
  · refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact h1 x hx
  · refine IsBigO.of_bound A ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    rw [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact h0 x hx.1 hx.2

theorem ray_re (ρ ψ : ℝ) : ((ρ : ℂ) * cexp (ψ * I)).re = ρ * Real.cos ψ := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem ray_mem_slitPlane {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : |ψ| ≤ 1) :
    (ρ : ℂ) * cexp (ψ * I) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff, ray_re]
  left
  refine mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
  · have := Real.pi_gt_three
    rw [abs_le] at hψ
    linarith [hψ.1, hψ.2]

theorem EC_differentiableAt (f : Phase) (X : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (EC f X) z := by
  have hc : ∀ e : ℝ, DifferentiableAt ℂ (fun z : ℂ => z ^ (e : ℂ)) z := fun e =>
    differentiableAt_id.cpow_const hz
  unfold EC uX fC Finsupp.sum
  apply DifferentiableAt.cexp
  apply DifferentiableAt.sub
  · exact (hc _).neg.div_const _
  · apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun e _ => (hc e).const_mul _

theorem ray_continuousOn {f : Phase} {X ψ : ℝ} (hψ : |ψ| ≤ 1) :
    ContinuousOn (fun ρ : ℝ => EC f X ((ρ : ℂ) * cexp (ψ * I)) - 1) (Ioi 0) := by
  intro ρ hρ
  have hd := EC_differentiableAt f X (ray_mem_slitPlane hρ hψ)
  exact (((hd.sub_const 1).continuousAt).comp (f := fun ρ : ℝ => (ρ : ℂ) * cexp (ψ * I))
    (by fun_prop)).continuousWithinAt

theorem psiX_le_one (f : Phase) (X : ℝ) : psiX f X ≤ 1 := min_le_left _ _

theorem ray_mconv {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {ψ : ℝ}
    (hψ : |ψ| ≤ psiX f X) {w : ℂ} (hw : -f.lowexp < w.re) (hw' : w.re < 0) :
    MellinConvergent (fun ρ : ℝ => EC f X ((ρ : ℂ) * cexp (ψ * I)) - 1) w :=
  mconv_of_bounds (A := 2 * Real.exp (1 / (4 * X)) * (1 / X + 2 * π * f.mass))
    (B := Real.exp (1 / (4 * X)) + 1) (ray_continuousOn (hψ.trans (psiX_le_one f X)))
    hf.lowexp_pos
    (fun ρ hρ hρ1 => norm_EC_ray_sub_one hf hX hρ hρ1 hψ)
    (fun ρ hρ => (norm_sub_le _ _).trans (by
      rw [norm_one]; linarith [norm_EC_ray_le hf hX (ρ := ρ) (by linarith) hψ])) hw hw'

theorem MX_eq_ray (f : Phase) (X : ℝ) (w : ℂ) :
    MX f X w = ∫ ρ : ℝ in Ioi 0, (EC f X ((ρ : ℂ) * cexp ((0:ℝ) * I)) - 1) * (ρ : ℂ) ^ (w - 1) := by
  unfold MX mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  simp [mul_comm]

theorem MX_rotate {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {ψ : ℝ}
    (hψ : |ψ| ≤ psiX f X) {w : ℂ} (hw : -f.lowexp < w.re) (hw' : w.re < 0) :
    MX f X w = cexp (ψ * I * w) *
      ∫ ρ : ℝ in Ioi 0, (EC f X ((ρ : ℂ) * cexp (ψ * I)) - 1) * (ρ : ℂ) ^ (w - 1) := by
  have hint : ∀ θ : ℝ, |θ| ≤ psiX f X → IntegrableOn
      (fun ρ : ℝ => (EC f X ((ρ : ℂ) * cexp (θ * I)) - 1) * (ρ : ℂ) ^ (w - 1)) (Ioi 0) := by
    intro θ hθ
    have := ray_mconv hf hX hθ hw hw'
    unfold MellinConvergent at this
    refine this.congr_fun (fun ρ _ => ?_) measurableSet_Ioi
    simp [mul_comm]
  have hd : ∀ ρ θ : ℝ, 0 < ρ → |θ| ≤ psiX f X →
      DifferentiableAt ℂ (fun z => EC f X z - 1) (ρ * cexp (θ * I)) := fun ρ θ hρ hθ =>
    (EC_differentiableAt f X (ray_mem_slitPlane hρ (hθ.trans (psiX_le_one f X)))).sub_const _
  have hlim : ∀ θ₁ θ₂ : ℝ, (∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → |θ| ≤ psiX f X) → ∀ ε > 0, ∃ r R : ℝ, 0 < r ∧
      ∀ ρ θ : ℝ, 0 < ρ → θ₁ ≤ θ → θ ≤ θ₂ → (ρ ≤ r ∨ R ≤ ρ) →
        ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ * ρ ^ w.re ≤ ε := by
    intro θ₁ θ₂ hθ ε hε
    set C₀ := 2 * Real.exp (1 / (4 * X)) * (1 / X + 2 * π * f.mass)
    have hC₀ : 0 ≤ C₀ := by have := f.mass_nonneg; positivity
    obtain ⟨r, hr, hr'⟩ := small_rpow (p := f.lowexp + w.re) (by linarith) hC₀ hε
    obtain ⟨R, hR, hR'⟩ := large_rpow (p := w.re) hw' (C := Real.exp (1 / (4 * X)) + 1)
      (by positivity) hε
    refine ⟨min r 1, max R 1, by positivity, fun ρ θ hρ h1 h2 hρ' => ?_⟩
    have hθ' := hθ θ h1 h2
    rcases hρ' with hρ' | hρ'
    · have hρ1 : ρ ≤ 1 := hρ'.trans (min_le_right _ _)
      calc ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ * ρ ^ w.re
          ≤ C₀ * ρ ^ f.lowexp * ρ ^ w.re := by
            gcongr
            exact norm_EC_ray_sub_one hf hX hρ hρ1 hθ'
        _ = C₀ * ρ ^ (f.lowexp + w.re) := by rw [mul_assoc, ← Real.rpow_add hρ]
        _ ≤ ε := hr' ρ hρ (hρ'.trans (min_le_left _ _))
    · have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ'
      calc ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ * ρ ^ w.re
          ≤ (Real.exp (1 / (4 * X)) + 1) * ρ ^ w.re := by
            gcongr
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one]
            linarith [norm_EC_ray_le hf hX hρ hθ']
        _ ≤ ε := hR' ρ ((le_max_left _ _).trans hρ')
  rw [MX_eq_ray]
  have h00 : |(0:ℝ)| ≤ psiX f X := by rw [abs_zero]; exact (psiX_pos hf hX).le
  have e0 : cexp (((0:ℝ):ℂ) * I * w) = 1 := by simp
  rcases le_total 0 ψ with h0 | h0
  · have := ray_rotate h0 w (fun ρ θ hρ h1 h2 => hd ρ θ hρ (by
        rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self ψ |>.trans hψ)))
      (hlim 0 ψ fun θ h1 h2 => by rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self ψ |>.trans hψ))
      (hint 0 h00) (hint ψ hψ)
    rw [e0, one_mul] at this
    exact this
  · have := ray_rotate h0 w (fun ρ θ hρ h1 h2 => hd ρ θ hρ (by
        rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs ψ) |>.trans hψ))
      (hlim ψ 0 fun θ h1 h2 => by
        rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs ψ) |>.trans hψ)
      (hint ψ hψ) (hint 0 h00)
    rw [e0, one_mul] at this
    exact this.symm

theorem exp_neg_abs_le {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Real.exp (-(b * |v|)) ≤ (1 + 2 / b ^ 2) * (1 + v ^ 2)⁻¹ := by
  have hx : 0 ≤ b * |v| := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 + (b * |v|) ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (b * |v|))⁻¹ ≤ (1 + (b * |v|) ^ 2 / 2)⁻¹ :=
        inv_anti₀ hpos (by nlinarith)
    _ ≤ (1 + 2 / b ^ 2) * (1 + v ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
          div_le_iff₀ hpos]
        have : (b * |v|) ^ 2 = b ^ 2 * v ^ 2 := by rw [mul_pow, sq_abs]
        rw [this]
        field_simp
        nlinarith [sq_nonneg v, sq_nonneg b, mul_nonneg (sq_nonneg b) (sq_nonneg v)]

theorem integrable_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => Real.exp (-(b * |v|))) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + 2 / b ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_abs_le hb v

theorem norm_cexp_line (ψ c v : ℝ) : ‖cexp (ψ * I * (c + v * I))‖ = Real.exp (-(ψ * v)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem MX_decay {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) :
    ∃ C, ∀ v : ℝ, ‖MX f X (c + v * I)‖ ≤ C * Real.exp (-(psiX f X * |v|)) := by
  set ψ := psiX f X
  have hψ := psiX_pos hf hX
  set J : ℝ → ℝ := fun θ => ∫ ρ : ℝ in Ioi 0, ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ * ρ ^ (c - 1)
  have hbd : ∀ θ : ℝ, |θ| ≤ ψ → ∀ v : ℝ,
      ‖MX f X (c + v * I)‖ ≤ Real.exp (-(θ * v)) * J θ := by
    intro θ hθ v
    have hw : -f.lowexp < (c + v * I : ℂ).re := by simpa using hc
    have hw' : (c + v * I : ℂ).re < 0 := by simpa using hc'
    rw [MX_rotate hf hX hθ hw hw', norm_mul, norm_cexp_line]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ]
    simp
  refine ⟨max (J ψ) (J (-ψ)), fun v => ?_⟩
  rcases le_total 0 v with h0 | h0
  · refine (hbd ψ (by rw [abs_of_pos hψ]) v).trans ?_
    rw [abs_of_nonneg h0, mul_comm]
    gcongr
    exact le_max_left _ _
  · refine (hbd (-ψ) (by rw [abs_neg, abs_of_pos hψ]) v).trans ?_
    rw [abs_of_nonpos h0, mul_comm, show -(-ψ * v) = -(ψ * -v) by ring]
    gcongr
    exact le_max_right _ _

theorem MX_differentiableAt {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {w : ℂ}
    (hw : -f.lowexp < w.re) (hw' : w.re < 0) : DifferentiableAt ℂ (MX f X) w := by
  have h0 : |(0:ℝ)| ≤ psiX f X := by rw [abs_zero]; exact (psiX_pos hf hX).le
  have hc := ray_continuousOn (f := f) (X := X) (h0.trans (psiX_le_one f X))
  have e : (fun y : ℝ => EC f X y - 1) =
      (fun ρ : ℝ => EC f X ((ρ : ℂ) * cexp (((0:ℝ):ℂ) * I)) - 1) := by
    funext y; simp
  unfold MX
  rw [e]
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -f.lowexp)
    (hc.locallyIntegrableOn measurableSet_Ioi) ?_ (by simpa using hw') ?_ hw
  · refine IsBigO.of_bound (Real.exp (1 / (4 * X)) + 1) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_EC_ray_le hf hX hx h0]
  · refine IsBigO.of_bound (2 * Real.exp (1 / (4 * X)) * (1 / X + 2 * π * f.mass)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    rw [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact norm_EC_ray_sub_one hf hX hx.1 hx.2 h0

theorem MX_vint {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) : Complex.VerticalIntegrable (MX f X) c := by
  obtain ⟨C, hC⟩ := MX_decay hf hX hc hc'
  have hcont : Continuous fun v : ℝ => MX f X (c + v * I) := by
    rw [continuous_iff_continuousAt]
    intro v
    have : DifferentiableAt ℂ (MX f X) (c + v * I) :=
      MX_differentiableAt hf hX (by simpa using hc) (by simpa using hc')
    exact this.continuousAt.comp (f := fun v : ℝ => (c : ℂ) + v * I) (by fun_prop)
  refine ((integrable_exp_neg_abs (psiX_pos hf hX)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun v => hC v)

theorem EC_sub_one_inversion {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) {y : ℝ} (hy : 0 < y) :
    EC f X y - 1 = (1 / (2 * π)) * ∫ v : ℝ, (y : ℂ) ^ (-(c + v * I)) * MX f X (c + v * I) := by
  have h0 : |(0:ℝ)| ≤ psiX f X := by rw [abs_zero]; exact (psiX_pos hf hX).le
  have hconv : MellinConvergent (fun y : ℝ => EC f X y - 1) c := by
    have := ray_mconv hf hX h0 (w := c) (by simpa using hc) (by simpa using hc')
    convert this using 2
    simp
  have hcont : ContinuousAt (fun y : ℝ => EC f X y - 1) y := by
    have := ray_continuousOn (f := f) (X := X) (h0.trans (psiX_le_one f X)) y hy
    have h2 := this.continuousAt (Ioi_mem_nhds hy)
    convert h2 using 2
    simp
  have := mellinInv_mellin_eq c (fun y : ℝ => EC f X y - 1) hy hconv (MX_vint hf hX hc hc') hcont
  rw [← this]
  unfold mellinInv MX
  simp [smul_eq_mul]

theorem MX_uniform {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 1 ≤ X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) (v : ℝ) :
    ‖MX f X (c + v * I)‖ ≤ 2 * (1 + 2 * π * f.mass) / (f.lowexp + c) + 2 / (-c) := by
  have hX0 : 0 < X := by linarith
  have h0 : |(0:ℝ)| ≤ psiX f X := by rw [abs_zero]; exact (psiX_pos hf hX0).le
  set w : ℂ := c + v * I
  have hconv : MellinConvergent (fun y : ℝ => EC f X y - 1) w := by
    have := ray_mconv hf hX0 h0 (w := w) (by simpa [w] using hc) (by simpa [w] using hc')
    convert this using 2
    simp
  unfold MellinConvergent at hconv
  have hcn : IntegrableOn (fun y : ℝ => ‖(y : ℂ) ^ (w - 1) • (EC f X y - 1)‖) (Ioi 0) := hconv.norm
  set A := 2 * (1 + 2 * π * f.mass)
  have hA : 0 ≤ A := by have := f.mass_nonneg; positivity
  have hp : 0 < f.lowexp + c := by linarith
  have hnorm : ∀ y : ℝ, 0 < y →
      ‖(y : ℂ) ^ (w - 1) • (EC f X y - 1)‖ = ‖EC f X y - 1‖ * y ^ (c - 1) := by
    intro y hy
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy, mul_comm]
    simp [w]
  unfold MX mellin
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hcn.mono_set Ioc_subset_Ioi_self)
    (hcn.mono_set (Ioi_subset_Ioi zero_le_one))]
  gcongr
  · have hint : IntegrableOn (fun y : ℝ => A * y ^ (f.lowexp + c - 1)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := f.lowexp + c - 1) (by linarith)).1
      exact this.const_mul A
    calc ∫ y : ℝ in Ioc 0 1, ‖(y : ℂ) ^ (w - 1) • (EC f X y - 1)‖
        ≤ ∫ y in Ioc 0 1, A * y ^ (f.lowexp + c - 1) := by
          refine setIntegral_mono_on (hcn.mono_set Ioc_subset_Ioi_self) hint
            measurableSet_Ioc fun y hy => ?_
          rw [hnorm y hy.1]
          calc ‖EC f X y - 1‖ * y ^ (c - 1) ≤ A * y ^ f.lowexp * y ^ (c - 1) :=
                mul_le_mul_of_nonneg_right (norm_EC_sub_one_ofReal hf hX hy.1.le hy.2)
                  (Real.rpow_nonneg hy.1.le _)
            _ = A * y ^ (f.lowexp + c - 1) := by
                rw [mul_assoc, ← Real.rpow_add hy.1]; ring_nf
      _ = A / (f.lowexp + c) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          simp only [sub_add_cancel, Real.one_rpow]
          rw [Real.zero_rpow hp.ne']
          ring
  · have hint : IntegrableOn (fun y : ℝ => 2 * y ^ (c - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
    calc ∫ y : ℝ in Ioi 1, ‖(y : ℂ) ^ (w - 1) • (EC f X y - 1)‖
        ≤ ∫ y in Ioi 1, 2 * y ^ (c - 1) := by
          refine setIntegral_mono_on (hcn.mono_set (Ioi_subset_Ioi zero_le_one)) hint
            measurableSet_Ioi fun y hy => ?_
          have hy0 : (0:ℝ) < y := lt_trans one_pos hy
          rw [hnorm y hy0]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith [norm_EC_ofReal_le f hX0 hy0.le]
      _ = 2 / (-c) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos]
          simp only [sub_add_cancel, Real.one_rpow]
          field_simp

end Selberg.GapTwo
