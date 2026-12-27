module

public import B0070.Gaussian.Mehler
public import B0172.Gaussian.DensityIntegral

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

export B0070 (mehlerKernel mehlerKernel_pos mehlerKernel_eq gaussianDensity_mul_mehlerKernel
  integral_comp_eq_integral_mehlerKernel_smul integral_comp_eq_integral_mul_mehlerKernel
  integrable_mul_exp_norm mehlerKernel_le)

theorem mehlerKernel_zero (x z : EuclideanSpace ℝ (Fin n)) : mehlerKernel 0 x z = 1 := by
  simp [mehlerKernel]

theorem mehlerKernel_comm (s : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s x z = mehlerKernel s z x := by
  unfold mehlerKernel
  rw [real_inner_comm, add_comm (‖x‖ ^ 2)]

end B0172
