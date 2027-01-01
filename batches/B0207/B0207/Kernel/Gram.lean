module

public import B0207.Block.KernelComparison
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set

def flowPoint (v : Fin 2 → ℝ) (s : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1 - s * v 0, w.2.1 - s * v 1, w.2.2 + s ^ 2 * (v 0 * v 1) / 2 - s * (v 0 * w.2.1))

def horizontalCombination (v : Fin 2 → ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  v 0 • horizontalVector 0 w + v 1 • horizontalVector 1 w

theorem flowPoint_zero (v : Fin 2 → ℝ) (w : ℝ × ℝ × ℝ) : flowPoint v 0 w = w := by
  simp [flowPoint]

theorem hasDerivAt_flowPoint (v : Fin 2 → ℝ) (w : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => flowPoint v s w) (horizontalCombination v (flowPoint v s w)) s := by
  have h1 : HasDerivAt (fun s : ℝ => w.1 - s * v 0) (-v 0) s :=
    (hasDerivAt_mul_const (v 0)).const_sub w.1
  have h2 : HasDerivAt (fun s : ℝ => w.2.1 - s * v 1) (-v 1) s :=
    (hasDerivAt_mul_const (v 1)).const_sub w.2.1
  have h3 : HasDerivAt (fun s : ℝ => w.2.2 + s ^ 2 * (v 0 * v 1) / 2 - s * (v 0 * w.2.1))
      (↑2 * s ^ 1 * (v 0 * v 1) / 2 - v 0 * w.2.1) s :=
    ((((hasDerivAt_pow 2 s).mul_const (v 0 * v 1)).div_const 2).const_add w.2.2).sub
      (hasDerivAt_mul_const (v 0 * w.2.1))
  unfold flowPoint
  refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h1 (HasDerivAt.prodMk h2 h3)) ?_
  simp only [horizontalCombination, horizontalVector]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

theorem fderiv_horizontalCombination {φ : ℝ × ℝ × ℝ → ℝ} (v : Fin 2 → ℝ) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ φ w (horizontalCombination v w) =
      v 0 * horizontalDerivative 0 φ w + v 1 * horizontalDerivative 1 φ w := by
  simp [horizontalCombination, horizontalDerivative, map_add, map_smul]

theorem eq_zero_of_horizontalCombination {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : ∀ w, v 0 * horizontalDerivative 0 φ w + v 1 * horizontalDerivative 1 φ w = 0)
    (w : ℝ × ℝ × ℝ) : φ w = 0 := by
  have hconst : ∀ s, φ (flowPoint v s w) = φ w := by
    intro s
    have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := s) (C := 0)
      (f := fun s => φ (flowPoint v s w))
      (fun t _ => (HasFDerivAt.comp_hasDerivAt t (hφ.differentiable _).hasFDerivAt
        (hasDerivAt_flowPoint v w t)).hasDerivWithinAt)
      (fun t _ => by rw [fderiv_horizontalCombination, h, norm_zero]) convex_univ
      (mem_univ _) (mem_univ _)
    simp only [zero_mul, flowPoint_zero, norm_le_zero_iff, sub_eq_zero] at hd
    exact hd
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  rcases hne with h0 | h1
  · rw [← hconst ((w.1 - 1) / v 0)]
    apply hφ.eq_zero_of_lt_norm
    refine lt_of_lt_of_le ?_ (norm_fst_le _)
    simp only [flowPoint, Real.norm_eq_abs]
    rw [div_mul_cancel₀ _ h0]
    norm_num
  · rw [← hconst ((w.2.1 - 1) / v 1)]
    apply hφ.eq_zero_of_lt_norm
    refine lt_of_lt_of_le ?_ (norm_snd_le _)
    refine lt_of_lt_of_le ?_ (norm_fst_le _)
    simp only [flowPoint, Real.norm_eq_abs]
    rw [div_mul_cancel₀ _ h1]
    norm_num

theorem gramMatrix_symm (i l : Fin 2) : gramMatrix i l = gramMatrix l i := by
  simp only [gramMatrix, mul_comm]

theorem gramMatrix_quadratic_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v 0 * v 0 * gramMatrix 0 0 + 2 * (v 0 * v 1) * gramMatrix 0 1 +
      v 1 * v 1 * gramMatrix 1 1 := by
  have hψ := isTestFunction_mollifier
  set Z : ℝ × ℝ × ℝ → ℝ := fun w =>
    v 0 * horizontalDerivative 0 mollifier w + v 1 * horizontalDerivative 1 mollifier w
  have hY0 := hψ.horizontalDerivative 0
  have hY1 := hψ.horizontalDerivative 1
  have hZc : Continuous Z :=
    (continuous_const.mul hY0.continuous).add (continuous_const.mul hY1.continuous)
  have hZs : HasCompactSupport Z :=
    (hY0.hasCompactSupport.mul_left).add hY1.hasCompactSupport.mul_left
  have hint : ∀ φ χ : ℝ × ℝ × ℝ → ℝ, IsTestFunction φ → IsTestFunction χ →
      Integrable fun w => φ w * χ w := fun φ χ hφ hχ =>
    (hφ.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hφ.hasCompactSupport.mul_right
  have hexp : v 0 * v 0 * gramMatrix 0 0 + 2 * (v 0 * v 1) * gramMatrix 0 1 +
      v 1 * v 1 * gramMatrix 1 1 = ∫ w, Z w ^ 2 := by
    have e : (fun w => Z w ^ 2) = fun w =>
        (v 0 * v 0) * (horizontalDerivative 0 mollifier w * horizontalDerivative 0 mollifier w) +
        (2 * (v 0 * v 1)) *
          (horizontalDerivative 0 mollifier w * horizontalDerivative 1 mollifier w) +
        (v 1 * v 1) *
          (horizontalDerivative 1 mollifier w * horizontalDerivative 1 mollifier w) := by
      funext w
      simp only [Z]
      ring
    have i00 := (hint _ _ hY0 hY0).const_mul (v 0 * v 0)
    have i01 := (hint _ _ hY0 hY1).const_mul (2 * (v 0 * v 1))
    have i11 := (hint _ _ hY1 hY1).const_mul (v 1 * v 1)
    have hA := integral_add i00 i01
    have hB := integral_add (i00.add i01) i11
    simp only [Pi.add_apply, integral_const_mul] at hA hB
    rw [e, hB, hA]
    rfl
  rw [hexp]
  by_contra hle
  push Not at hle
  have hZ : ∀ w, Z w = 0 := by
    intro w
    by_contra hw
    have hpos := (show Continuous fun w => Z w ^ 2 by fun_prop
      ).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume)
      (hZs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) (fun w => sq_nonneg (Z w))
      (x := w) (pow_ne_zero 2 hw)
    linarith
  have h0 := eq_zero_of_horizontalCombination hψ hv hZ
  have h1 := integral_mollifier_sq
  simp [h0] at h1

theorem gramMatrix_zero_zero_pos : 0 < gramMatrix 0 0 := by
  have h := gramMatrix_quadratic_pos (v := ![1, 0]) (by
    intro h
    have := congrFun h 0
    simp at this)
  simpa using h

theorem gramMatrix_det_pos : 0 < gramMatrix 0 0 * gramMatrix 1 1 - gramMatrix 0 1 ^ 2 := by
  have hS := gramMatrix_zero_zero_pos
  have h := gramMatrix_quadratic_pos (v := ![-gramMatrix 0 1, gramMatrix 0 0]) (by
    intro h
    have := congrFun h 1
    simp at this
    linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have : 0 < gramMatrix 0 0 * (gramMatrix 0 0 * gramMatrix 1 1 - gramMatrix 0 1 ^ 2) := by
    nlinarith
  exact pos_of_mul_pos_right this hS.le

def choleskyFactor (j i : Fin 2) : ℝ :=
  if j = 0 then
    (if i = 0 then Real.sqrt (gramMatrix 0 0) else gramMatrix 0 1 / Real.sqrt (gramMatrix 0 0))
  else
    (if i = 0 then 0 else
      Real.sqrt (gramMatrix 1 1 - gramMatrix 0 1 ^ 2 / gramMatrix 0 0))

theorem sum_choleskyFactor_mul (i l : Fin 2) :
    ∑ j : Fin 2, choleskyFactor j i * choleskyFactor j l = gramMatrix i l := by
  have hS := gramMatrix_zero_zero_pos
  have hdet := gramMatrix_det_pos
  have hsq : Real.sqrt (gramMatrix 0 0) ^ 2 = gramMatrix 0 0 := Real.sq_sqrt hS.le
  have hne : Real.sqrt (gramMatrix 0 0) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  have hr : 0 ≤ gramMatrix 1 1 - gramMatrix 0 1 ^ 2 / gramMatrix 0 0 := by
    rw [sub_nonneg, div_le_iff₀ hS]
    nlinarith
  have hsq2 := Real.sq_sqrt hr
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases l <;> simp [choleskyFactor]
  · rw [← sq, hsq]
  · field_simp
  · rw [gramMatrix_symm 1 0]
    field_simp
  · rw [← sq, ← sq, div_pow, hsq, hsq2]
    ring

theorem choleskyFactor_one_one_pos : 0 < choleskyFactor 1 1 := by
  have hS := gramMatrix_zero_zero_pos
  have hdet := gramMatrix_det_pos
  simp only [choleskyFactor, one_ne_zero, ↓reduceIte]
  refine Real.sqrt_pos.mpr ?_
  rw [sub_pos, div_lt_iff₀ hS]
  nlinarith

theorem choleskyFactor_zero_zero_pos : 0 < choleskyFactor 0 0 := by
  simp only [choleskyFactor, ↓reduceIte]
  exact Real.sqrt_pos.mpr gramMatrix_zero_zero_pos

end

end B0207
