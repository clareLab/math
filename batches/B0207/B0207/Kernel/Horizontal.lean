module

public import B0207.Kernel.Translation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace B0207

noncomputable section

open Set

def horizontalVector (i : Fin 2) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (if i = 0 then -1 else 0, if i = 0 then 0 else -1, if i = 0 then -w.2.1 else 0)

def horizontalDerivative (i : Fin 2) (φ : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ φ w (horizontalVector i w)

theorem horizontalStep_neg_mul (i : Fin 2) (s : ℝ) (w : ℝ × ℝ × ℝ) :
    heisenbergMul (horizontalStep i (-s)) w = w + s • horizontalVector i w := by
  fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [heisenbergMul, horizontalStep, horizontalVector] <;> ring

theorem horizontalVector_add_smul (i : Fin 2) (s : ℝ) (w : ℝ × ℝ × ℝ) :
    horizontalVector i (w + s • horizontalVector i w) = horizontalVector i w := by
  fin_cases i <;> simp [horizontalVector]

theorem contDiff_horizontalVector (i : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (horizontalVector i) := by
  fin_cases i
  · show ContDiff ℝ n (horizontalVector 0)
    have h : horizontalVector 0 = fun w => ((-1 : ℝ), (0 : ℝ), -w.2.1) := by
      funext w
      simp [horizontalVector]
    rw [h]
    fun_prop
  · show ContDiff ℝ n (horizontalVector 1)
    have h : horizontalVector 1 = fun _ => ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
      funext w
      simp [horizontalVector]
    rw [h]
    fun_prop

theorem contDiff_horizontalDerivative (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ} {n : ℕ}
    (hφ : ContDiff ℝ (n + 1) φ) : ContDiff ℝ n (horizontalDerivative i φ) :=
  (hφ.fderiv_right (m := n) le_rfl).clm_apply (contDiff_horizontalVector i)

theorem support_horizontalDerivative_subset (i : Fin 2) (φ : ℝ × ℝ × ℝ → ℝ) :
    Function.support (horizontalDerivative i φ) ⊆ tsupport φ := by
  intro w hw
  apply support_fderiv_subset (𝕜 := ℝ)
  intro h0
  apply hw
  simp [horizontalDerivative, h0]

theorem tsupport_horizontalDerivative_subset (i : Fin 2) (φ : ℝ × ℝ × ℝ → ℝ) :
    tsupport (horizontalDerivative i φ) ⊆ tsupport φ :=
  closure_minimal (support_horizontalDerivative_subset i φ) (isClosed_tsupport φ)

theorem hasCompactSupport_horizontalDerivative (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (horizontalDerivative i φ) :=
  hφ.mono' (support_horizontalDerivative_subset i φ)

theorem hasDerivAt_horizontal (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (w : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t => φ (heisenbergMul (horizontalStep i (-t)) w))
      (horizontalDerivative i φ (heisenbergMul (horizontalStep i (-s)) w)) s := by
  have hcurve :
      HasDerivAt (fun t : ℝ => w + t • horizontalVector i w) (horizontalVector i w) s := by
    simpa using ((hasDerivAt_id s).smul_const (horizontalVector i w)).const_add w
  have h := HasFDerivAt.comp_hasDerivAt s
    (hφ (w + s • horizontalVector i w)).hasFDerivAt hcurve
  simp only [horizontalStep_neg_mul, horizontalDerivative, horizontalVector_add_smul]
  exact h

theorem abs_horizontal_sub_le (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {M : ℝ} (hM : ∀ w, |horizontalDerivative i φ w| ≤ M) (w : ℝ × ℝ × ℝ) (s : ℝ) :
    |φ (heisenbergMul (horizontalStep i (-s)) w) - φ w| ≤ M * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => φ (heisenbergMul (horizontalStep i (-t)) w))
    (fun t _ => (hasDerivAt_horizontal i hφ w t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hM _) convex_univ (mem_univ 0) (mem_univ s)
  simpa using h

theorem abs_horizontal_taylor_le (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hY : Differentiable ℝ (horizontalDerivative i φ)) {M : ℝ}
    (hM : ∀ w, |horizontalDerivative i (horizontalDerivative i φ) w| ≤ M)
    (w : ℝ × ℝ × ℝ) (h : ℝ) :
    |φ (heisenbergMul (horizontalStep i (-h)) w) - φ w - h * horizontalDerivative i φ w| ≤
      M * h ^ 2 := by
  have hderiv : ∀ t, HasDerivAt
      (fun t => φ (heisenbergMul (horizontalStep i (-t)) w) - t * horizontalDerivative i φ w)
      (horizontalDerivative i φ (heisenbergMul (horizontalStep i (-t)) w) -
        horizontalDerivative i φ w) t := by
    intro t
    exact ((hasDerivAt_horizontal i hφ w t).sub
      ((hasDerivAt_id t).mul_const (horizontalDerivative i φ w))).congr_deriv (by simp)
  have hmem : ∀ {t : ℝ}, |t| ≤ |h| → t ∈ Icc (-|h|) |h| := fun ht => abs_le.mp ht
  have hbound : ∀ t ∈ Icc (-|h|) |h|, ‖horizontalDerivative i φ
      (heisenbergMul (horizontalStep i (-t)) w) - horizontalDerivative i φ w‖ ≤ M * |h| := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    exact (abs_horizontal_sub_le i hY hM w t).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM0)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := h)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound (convex_Icc _ _)
    (hmem (by simp)) (hmem le_rfl)
  simp only [neg_zero, horizontalStep_zero, zero_heisenbergMul, zero_mul, sub_zero,
    Real.norm_eq_abs] at key
  have e : φ (heisenbergMul (horizontalStep i (-h)) w) - φ w - h * horizontalDerivative i φ w =
      φ (heisenbergMul (horizontalStep i (-h)) w) - h * horizontalDerivative i φ w - φ w := by
    ring
  rw [e]
  calc _ ≤ M * |h| * |h| := key
    _ = M * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end

end B0207
