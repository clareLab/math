module

public import SelbergOrthogonality.TwistPrimitive.GammaLog
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open Selberg.Explicit

namespace Selberg.ZeroCount

theorem log_norm_arg (A : Archimedean) (j : Fin A.r) {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2)
    (hy : 4 + 4 * ‖A.shift j‖ / A.weight j ≤ y) :
    |Real.log ‖(A.weight j : ℂ) * ((x : ℂ) + y * I) + A.shift j‖ -
      (Real.log y + Real.log (A.weight j))| ≤ Real.log 2 := by
  set wt := A.weight j with hwt
  set μ := A.shift j with hμ
  have hw : 0 < wt := A.hw j
  have hμ0 : 0 ≤ ‖μ‖ := norm_nonneg _
  have h4 : 4 * ‖μ‖ / wt * wt = 4 * ‖μ‖ := by field_simp
  have hy4 : 4 ≤ y := by
    have : 0 ≤ 4 * ‖μ‖ / wt := by positivity
    linarith
  have hwty : 4 * wt + 4 * ‖μ‖ ≤ wt * y := by nlinarith
  have hy0 : 0 < y := by linarith
  set w : ℂ := (wt : ℂ) * ((x : ℂ) + y * I) + μ with hwdef
  have him : w.im = wt * y + μ.im := by simp [hwdef]
  have hlow : wt * y / 2 ≤ ‖w‖ := by
    have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h2 : |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
    rw [him] at h1
    have h3 : wt * y + μ.im ≤ |wt * y + μ.im| := le_abs_self _
    linarith [neg_abs_le μ.im]
  have hup : ‖w‖ ≤ 2 * (wt * y) := by
    have h1 : ‖w‖ ≤ ‖(wt : ℂ) * ((x : ℂ) + y * I)‖ + ‖μ‖ := norm_add_le _ _
    have h2 : ‖(wt : ℂ) * ((x : ℂ) + y * I)‖ ≤ wt * (x + y) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      refine (norm_add_le _ _).trans ?_
      simp [abs_of_nonneg hx0, abs_of_pos hy0]
    nlinarith
  have hpos : 0 < wt * y := by positivity
  have hwpos : 0 < ‖w‖ := by linarith
  have e : Real.log y + Real.log wt = Real.log (wt * y) := by
    rw [Real.log_mul hw.ne' hy0.ne', add_comm]
  rw [e, abs_le]
  constructor
  · have : Real.log (wt * y / 2) ≤ Real.log ‖w‖ := Real.log_le_log (by positivity) hlow
    rw [Real.log_div hpos.ne' (by norm_num)] at this
    linarith
  · have : Real.log ‖w‖ ≤ Real.log (2 * (wt * y)) := Real.log_le_log hwpos hup
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    linarith

def degY (A : Archimedean) : ℝ := 4 + ∑ j, 4 * ‖A.shift j‖ / A.weight j

theorem degY_ge (A : Archimedean) (j : Fin A.r) : 4 + 4 * ‖A.shift j‖ / A.weight j ≤ degY A := by
  unfold degY
  have := Finset.single_le_sum (f := fun j => 4 * ‖A.shift j‖ / A.weight j)
    (fun j _ => div_nonneg (by positivity) (A.hw j).le) (Finset.mem_univ j)
  linarith

theorem re_logDeriv_factor_two (A : Archimedean) :
    ∃ C : ℝ, ∀ y : ℝ, degY A ≤ y →
      |(logDeriv A.factor ((2 : ℂ) + y * I)).re - A.degree / 2 * Real.log y| ≤ C := by
  set B : Fin A.r → ℝ := fun j => ∑' n : ℕ, ((2 * A.weight j + n) ^ 2)⁻¹ with hB
  refine ⟨|Real.log A.Q| + ∑ j, A.weight j * (|Real.log (A.weight j)| + Real.log 2 + B j),
    fun y hy => ?_⟩
  have hs : 0 < ((2 : ℂ) + y * I).re := by simp
  rw [logDeriv_factor A hs]
  have hre : ((Real.log A.Q : ℂ) + ∑ j, (A.weight j : ℂ) *
      Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re =
      Real.log A.Q + ∑ j, A.weight j *
        (Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re := by
    simp [Complex.re_sum]
  rw [hre]
  have hdeg : A.degree / 2 * Real.log y = ∑ j, A.weight j * Real.log y := by
    unfold Archimedean.degree
    rw [← Finset.sum_mul]
    ring
  rw [hdeg]
  have hj : ∀ j, |A.weight j *
      (Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re -
        A.weight j * Real.log y| ≤ A.weight j * (|Real.log (A.weight j)| + Real.log 2 + B j) := by
    intro j
    have hw := A.hw j
    set w : ℂ := A.weight j * ((2 : ℂ) + y * I) + A.shift j with hwdef
    have hwre : 2 * A.weight j ≤ w.re := by
      have : w.re = 2 * A.weight j + (A.shift j).re := by simp [hwdef]; ring
      rw [this]
      linarith [A.hs j]
    have h1 := Selberg.digamma_re_sub_log_le (z := w) (by positivity) hwre
    have h2 := log_norm_arg A j (x := 2) (y := y) (by norm_num) le_rfl ((degY_ge A j).trans hy)
    have h2' : |Real.log ‖w‖ - (Real.log y + Real.log (A.weight j))| ≤ Real.log 2 := by
      have e : w = (A.weight j : ℂ) * (((2 : ℝ) : ℂ) + y * I) + A.shift j := by
        simp [hwdef]
      rw [e]
      exact h2
    rw [← mul_sub, abs_mul, abs_of_pos hw]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    have e : (Complex.digamma w).re - Real.log y =
        ((Complex.digamma w).re - Real.log ‖w‖) +
          (Real.log ‖w‖ - (Real.log y + Real.log (A.weight j))) + Real.log (A.weight j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith
  have hsum : |∑ j, A.weight j *
      (Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re -
        ∑ j, A.weight j * Real.log y| ≤
      ∑ j, A.weight j * (|Real.log (A.weight j)| + Real.log 2 + B j) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)
  have e : Real.log A.Q + ∑ j, A.weight j *
      (Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re -
        ∑ j, A.weight j * Real.log y =
      Real.log A.Q + (∑ j, A.weight j *
        (Complex.digamma (A.weight j * ((2 : ℂ) + y * I) + A.shift j)).re -
          ∑ j, A.weight j * Real.log y) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hsum)

theorem norm_logDeriv_factor_le (A : Archimedean) :
    ∃ C : ℝ, ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ 2 → 3 ≤ y →
      ‖logDeriv A.factor ((x : ℂ) + y * I)‖ ≤ C * Real.log y := by
  have hex := fun j => Complex.exists_norm_digamma_le_log (a := A.weight j / 2)
    (b := 2 * A.weight j + (A.shift j).re) (by linarith [A.hw j])
  choose C hC0 hC using hex
  set K : Fin A.r → ℝ := fun j => A.weight j + |(A.shift j).im| + 2 with hK
  refine ⟨|Real.log A.Q| + ∑ j, A.weight j * (C j * (Real.log (K j) + 1)), fun x y hx1 hx2 hy => ?_⟩
  have hs : 0 < ((x : ℂ) + y * I).re := by simp; linarith
  have hlogy : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rw [logDeriv_factor A hs]
  have hj : ∀ j, ‖(A.weight j : ℂ) *
      Complex.digamma (A.weight j * ((x : ℂ) + y * I) + A.shift j)‖ ≤
      A.weight j * (C j * (Real.log (K j) + 1)) * Real.log y := by
    intro j
    have hw := A.hw j
    set w : ℂ := A.weight j * ((x : ℂ) + y * I) + A.shift j with hwdef
    have hwre : w.re = A.weight j * x + (A.shift j).re := by simp [hwdef]
    have hwim : w.im = A.weight j * y + (A.shift j).im := by simp [hwdef]
    have h1 := hC j w (by rw [hwre]; nlinarith [A.hs j]) (by rw [hwre]; nlinarith)
    have hKpos : 0 < K j := by simp only [hK]; positivity
    have him : |w.im| + 2 ≤ K j * y := by
      rw [hwim]
      have := abs_add_le (A.weight j * y) (A.shift j).im
      rw [abs_of_pos (by positivity : 0 < A.weight j * y)] at this
      simp only [hK]
      nlinarith [abs_nonneg (A.shift j).im]
    have hl : Real.log (|w.im| + 2) ≤ (Real.log (K j) + 1) * Real.log y := by
      calc Real.log (|w.im| + 2) ≤ Real.log (K j * y) :=
            Real.log_le_log (by positivity) him
        _ = Real.log (K j) + Real.log y := Real.log_mul hKpos.ne' (by linarith)
        _ ≤ (Real.log (K j) + 1) * Real.log y := by
            have hK1 : 0 ≤ Real.log (K j) := Real.log_nonneg (by simp only [hK]; linarith [abs_nonneg (A.shift j).im])
            nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    calc A.weight j * ‖Complex.digamma w‖ ≤ A.weight j * (C j * Real.log (|w.im| + 2)) :=
          mul_le_mul_of_nonneg_left h1 hw.le
      _ ≤ A.weight j * (C j * ((Real.log (K j) + 1) * Real.log y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (hC0 j).le) hw.le
      _ = A.weight j * (C j * (Real.log (K j) + 1)) * Real.log y := by ring
  calc ‖(Real.log A.Q : ℂ) + ∑ j, (A.weight j : ℂ) *
        Complex.digamma (A.weight j * ((x : ℂ) + y * I) + A.shift j)‖
      ≤ |Real.log A.Q| + ∑ j, A.weight j * (C j * (Real.log (K j) + 1)) * Real.log y := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ ≤ (|Real.log A.Q| + ∑ j, A.weight j * (C j * (Real.log (K j) + 1))) * Real.log y := by
        rw [add_mul, Finset.sum_mul]
        have : |Real.log A.Q| ≤ |Real.log A.Q| * Real.log y := by
          nlinarith [abs_nonneg (Real.log A.Q)]
        linarith

end Selberg.ZeroCount
