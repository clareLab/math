module

public import B0197.Separation.KernelBound

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ}

theorem tableDensity_nonneg [Fact (0 < l)]
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (ξ : Fin l ⊕ Fin l → ℝ)
    (χ : C(TableSpace k, ℝ)) (g : Heis l) : 0 ≤ tableDensity Ξ ξ χ g :=
  mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => by positivity)

theorem horizCoord_rectangleSteps (v w : (Fin l → ℝ) × (Fin l → ℝ)) (R : ℝ) :
    horizCoord (rectangleSteps v w R 0) = R • horizCoord v ∧
      horizCoord (rectangleSteps v w R 1) = R⁻¹ • horizCoord w ∧
        horizCoord (rectangleSteps v w R 2) = (-R) • horizCoord v ∧
          horizCoord (rectangleSteps v w R 3) = (-R⁻¹) • horizCoord w := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
    simp [rectangleSteps, horizCoord_smul, horizCoord_neg]

theorem sum_range_four_tableDensity [Fact (0 < l)]
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (v w : (Fin l → ℝ) × (Fin l → ℝ)) {R : ℝ} (hR : 0 < R) (χ : C(TableSpace k, ℝ))
    (g : Heis l) :
    ∑ j ∈ Finset.range 4, tableDensity Ξ (horizCoord (rectangleSteps v w R j)) χ g =
      2 * R * tableDensity Ξ (horizCoord v) χ g + 2 * R⁻¹ * tableDensity Ξ (horizCoord w) χ g := by
  obtain ⟨h0, h1, h2, h3⟩ := horizCoord_rectangleSteps v w R
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2, h3, tableDensity_smul, tableDensity_smul, tableDensity_smul, tableDensity_smul,
    abs_neg, abs_neg, abs_of_pos hR, abs_of_pos (inv_pos.2 hR)]
  ring

end

end B0197
