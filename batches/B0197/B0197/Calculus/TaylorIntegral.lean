module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace B0197

open MeasureTheory Set
open scoped ContDiff

noncomputable section

theorem exists_eq_zero_of_abs_gt {φ : ℝ → ℝ} (hs : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ t, R < |t| → φ t = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

theorem integral_posPart_mul_deriv_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (y : ℝ) :
    ∫ t, max (y - t) 0 * deriv (deriv φ) t = φ y := by
  obtain ⟨hd1, hφ1⟩ := contDiff_infty_iff_deriv.1 hφ
  obtain ⟨hd2, hφ2⟩ := contDiff_infty_iff_deriv.1 hφ1
  obtain ⟨R, hR⟩ := exists_eq_zero_of_abs_gt hs
  obtain ⟨R', hR'⟩ := exists_eq_zero_of_abs_gt hs.deriv
  obtain ⟨R'', hR''⟩ := exists_eq_zero_of_abs_gt hs.deriv.deriv
  have h0 := abs_nonneg R
  have h0' := abs_nonneg R'
  have h0'' := abs_nonneg R''
  have hy0 := abs_nonneg y
  set B := |R| + |R'| + |R''| + |y| + 1
  have hBpos : 0 < B := by positivity
  have ha : -B ≤ y := by linarith [neg_abs_le y]
  have habs : |-B| = B := by rw [abs_neg, abs_of_pos hBpos]
  set f := fun t : ℝ => max (y - t) 0 * deriv (deriv φ) t
  have hf : Continuous f :=
    ((continuous_const.sub continuous_id).max continuous_const).mul hφ2.continuous
  have hcompl : ∀ t ∉ Ioc (-B) y, f t = 0 := fun t ht => by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · have : R'' < |t| := by linarith [neg_le_abs t, le_abs_self R'']
      simp only [f, hR'' t this, mul_zero]
    · simp only [f, max_eq_right (by linarith : y - t ≤ 0), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le ha]
  set F := fun t : ℝ => (y - t) * deriv φ t + φ t
  have hF : ∀ t ∈ uIcc (-B) y, HasDerivAt F (f t) t := fun t ht => by
    rw [uIcc_of_le ha] at ht
    have h := (((hasDerivAt_id' t).const_sub y).mul (hd2 t).hasDerivAt).add (hd1 t).hasDerivAt
    simp only [f, max_eq_left (sub_nonneg.2 ht.2)]
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable (-B) y)]
  have h1 : φ (-B) = 0 := hR (-B) (by rw [habs]; linarith [le_abs_self R])
  have h2 : deriv φ (-B) = 0 := hR' (-B) (by rw [habs]; linarith [le_abs_self R'])
  simp only [F, sub_self, zero_mul, zero_add, h1, h2, mul_zero, add_zero, sub_zero]

end

end B0197
