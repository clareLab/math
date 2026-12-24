module

public import B0049.Comparison.Basic
public import B0049.OneDim.Sector
public import B0084.OneDim.StrictCrossing
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049

theorem strictAnti_tail : StrictAnti tail :=
  strictAnti_of_deriv_neg fun x ↦ by
    rw [(hasDerivAt_tail x).deriv]
    exact neg_lt_zero.2 (phi_pos x)

theorem eq_neg_of_integral_tail_max {P Q : ℝ} (hP : 0 < P) (hQ : Q < 0)
    (h : ∫ t, tail (max (P * t) (Q * t)) * t ∂gaussianReal 0 1 = 0) : P = -Q := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ tail (max (P * t) (Q * t)) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hgdef]
    exact (continuous_tail.comp ((continuous_const.mul continuous_id).max
      (continuous_const.mul continuous_id))).measurable
  have hint := integrable_pow_mul_phi_mul hgm (fun t ↦ by rw [hgdef]; exact tail_nonneg _)
    (fun t ↦ by rw [hgdef]; exact tail_le_one _) 1
  simp only [pow_one] at hint
  have h' : ∫ t, t * (phi t * g t) = 0 := by
    rw [← h, integral_gaussianReal_eq]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [hgdef, smul_eq_mul]
    ring
  obtain ⟨hneg, hsplit⟩ := integral_mul_phi_mul_eq hint
  have hpos_int : IntegrableOn (fun t ↦ -t * (phi t * g (-t)) + t * (phi t * g t)) (Ioi 0) :=
    hneg.add hint.integrableOn
  have hval : ∀ t, 0 < t → -t * (phi t * g (-t)) + t * (phi t * g t) =
      t * phi t * (tail (P * t) - tail (-Q * t)) := by
    intro t ht
    have h1 : max (P * t) (Q * t) = P * t := max_eq_left (by nlinarith)
    have h2 : max (P * -t) (Q * -t) = -Q * t := by
      rw [max_eq_right (by nlinarith)]
      ring
    simp only [hgdef, h1, h2]
    ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h3 := setIntegral_Ioi_pos hpos_int fun t ht ↦ by
      rw [hval t ht]
      exact mul_pos (mul_pos ht (phi_pos t)) (sub_pos.2 (strictAnti_tail (by nlinarith)))
    linarith
  · have h3 := setIntegral_Ioi_pos
      (f := fun t ↦ -(-t * (phi t * g (-t)) + t * (phi t * g t))) hpos_int.neg fun t ht ↦ by
        rw [hval t ht]
        exact neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos ht (phi_pos t))
          (sub_neg.2 (strictAnti_tail (by nlinarith))))
    rw [integral_neg] at h3
    linarith

end B0084
