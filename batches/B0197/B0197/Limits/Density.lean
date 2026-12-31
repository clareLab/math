module

public import B0197.Limits.Marginal
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set ProbabilityTheory

noncomputable section

variable {l : ℕ} {K : Type*} [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K]

theorem integral_eq_integral_rnDeriv (μ : Measure (Heis l × K)) [IsFiniteMeasure μ]
    (hac : μ.fst ≪ volume) {F : Heis l × K → ℝ} (hF : Integrable F μ) :
    ∫ z, F z ∂μ = ∫ g, (μ.fst.rnDeriv volume g).toReal * ∫ y, F (g, y) ∂(μ.condKernel g) := by
  have hd := μ.disintegrate μ.condKernel
  have hF' : Integrable F (μ.fst ⊗ₘ μ.condKernel) := by rwa [hd]
  calc ∫ z, F z ∂μ = ∫ z, F z ∂(μ.fst ⊗ₘ μ.condKernel) := by rw [hd]
    _ = ∫ g, ∫ y, F (g, y) ∂(μ.condKernel g) ∂μ.fst := Measure.integral_compProd hF'
    _ = ∫ g, ∫ y, F (g, y) ∂(μ.condKernel g) ∂(volume.withDensity (μ.fst.rnDeriv volume)) := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          (Measure.rnDeriv_lt_top _ _)]
        simp only [smul_eq_mul]

theorem abs_integral_le_integral_rnDeriv (μ : Measure (Heis l × K)) [IsFiniteMeasure μ]
    (hac : μ.fst ≪ volume) {f F : Heis l × K → ℝ} (hf : Integrable f μ) (hF : Integrable F μ)
    (hfF : ∀ z, |f z| ≤ F z) :
    |∫ z, f z ∂μ| ≤ ∫ g, (μ.fst.rnDeriv volume g).toReal * ∫ y, F (g, y) ∂(μ.condKernel g) := by
  rw [← integral_eq_integral_rnDeriv μ hac hF]
  exact (abs_integral_le_integral_abs).trans (integral_mono hf.abs hF hfF)

end

end B0197
