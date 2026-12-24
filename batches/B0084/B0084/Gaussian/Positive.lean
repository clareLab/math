module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_pos_of_isOpen {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < stdGaussian E U := by
  set b := stdOrthonormalBasis ℝ E
  have hT : Continuous (fun y : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, y i • b i) := by fun_prop
  rw [stdGaussian, Measure.map_apply hT.measurable hU.measurableSet]
  obtain ⟨x, hx⟩ := hne
  have hpre : IsOpen ((fun y : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, y i • b i) ⁻¹' U) :=
    hU.preimage hT
  have hy0 : (fun i ↦ b.repr x i) ∈
      (fun y : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, y i • b i) ⁻¹' U := by
    simp only [mem_preimage]
    rwa [b.sum_repr]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre _ hy0
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [ball_pi _ hε, Measure.pi_pi]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ h0 ↦ ?_)
  have h := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h0
  rw [Real.volume_ball, ENNReal.ofReal_eq_zero] at h
  linarith

end B0084
