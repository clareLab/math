module

public import B0142.Expansion.Attainment

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

theorem sharp_recovery_attained (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V G : Ω → EuclideanSpace ℝ (Fin d)) (hV : Measurable V)
    (hG : Measurable G) (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G V P)
    (hpos : 0 < covarianceHSNorm P V) :
    Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) /
        (2 * covarianceHSNorm P V * √(klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
          (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)).toReal)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) /
        (2 * covarianceHSNorm P V * √(klDiv (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal)) (𝓝[>] 0) (𝓝 1) := by
  have hc1 : ‖∫ x, V x ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  have hW : Measurable fun ω ↦ V ω - ∫ x, V x ∂P := hV.sub_const _
  have hb : ∀ ω, ‖V ω - ∫ x, V x ∂P‖ ≤ 2 := fun ω ↦
    (norm_sub_le _ _).trans (by linarith [hV1 ω])
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ hV1)
  have h0 : ∫ ω, (V ω - ∫ x, V x ∂P) ∂P = 0 := by
    rw [integral_sub hVi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hσ2 : covarianceHSNorm P V ^ 2 =
      ∫ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ∂P := by
    rw [covarianceHSNorm, Real.sq_sqrt (integral_nonneg fun ω ↦
      integral_nonneg fun ω' ↦ sq_nonneg _)]
  have hR : Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) /
      t ^ 2) (𝓝[>] 0) (𝓝 (covarianceHSNorm P V ^ 2)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
      tendsto_integral_sq_div (P := P) hW hb h0 (e := EuclideanSpace.basisFun (Fin d) ℝ j)
        (le_of_eq ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j))
    rw [sum_integral_sq_eq hW hb, ← hσ2] at hsum
    refine Tendsto.congr (fun t ↦ ?_) hsum
    rw [varianceCondExp_shift_eq hV hV1 hG hGlaw hind t, Finset.sum_div]
  have hψf := tendsto_integral_div_pow_four (P := P) measurable_klFun
    (fun s hs ↦ ⟨klFun_nonneg (by linarith),
      (klFun_le_sq (by linarith)).trans (by nlinarith [sq_nonneg (s - 1)])⟩)
    (fun s hs ↦ abs_klFun_sub_le hs) hW hb h0
  have hψr := tendsto_integral_div_pow_four (P := P) (ψ := fun s ↦ s - 1 - log s)
    ((measurable_id.sub_const 1).sub measurable_log)
    (fun s hs ↦ ⟨by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
      linarith, sub_one_sub_log_le_sq hs⟩)
    (fun s hs ↦ (abs_sub_one_sub_log_sub_le hs).trans
      (by nlinarith [pow_nonneg (abs_nonneg (s - 1)) 3])) hW hb h0
  simp only at hψr
  rw [integral_quadratic_sq_eq hW hb, ← hσ2] at hψf hψr
  constructor
  · refine tendsto_ratio_of_limits hpos hR (Tendsto.congr (fun t ↦ ?_) hψr)
    rw [(toReal_klDiv_shift_eq hV hG hGlaw hind t).2]
  · refine tendsto_ratio_of_limits hpos hR (Tendsto.congr (fun t ↦ ?_) hψf)
    rw [(toReal_klDiv_shift_eq hV hG hGlaw hind t).1]

end B0142
