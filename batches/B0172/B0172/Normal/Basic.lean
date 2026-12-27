module

public import B0070.Normal.Basic

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set Filter Topology

export B0070 (phi phi_pos phi_nonneg phi_neg phi_eq_mul_exp phi_le_phi phi_le phi_zero_le_half
  continuous_phi gaussianPDFReal_zero_one integral_gaussianReal_eq hasDerivAt_phi
  integrable_pow_mul_exp integrable_pow_mul_phi integrable_phi tendsto_phi_atTop
  tendsto_mul_phi_atTop integral_phi integral_Iic_zero_phi normalCdf normalCdf_eq
  hasDerivAt_normalCdf continuous_normalCdf strictMono_normalCdf normalCdf_zero integral_Ioi_phi
  integral_Ici_phi normalCdf_neg gaussianReal_real_eq_setIntegral gaussianReal_real_Iic
  gaussianReal_real_Ici cdf_gaussianReal tendsto_normalCdf_atTop tendsto_normalCdf_atBot
  normalCdf_nonneg normalCdf_pos normalCdf_lt_one normalCdf_le_one nonneg_of_hasDerivAt_nonpos
  integral_Ioi_mul_phi integral_Ioi_sq_mul_phi integral_posPart_mul_phi normalCdf_neg_le_mills
  phi_le_mills integral_Ioi_sq_mul_phi_le two_pow_le_exp integral_sq_tail_le exp_quarter_le
  normalCdf_tail_le_of_close)

theorem measurable_phi : Measurable phi := continuous_phi.measurable

theorem gaussianReal_zero_one_eq : gaussianReal 0 1 = volume.withDensity
    (fun t ↦ ENNReal.ofReal (phi t)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  congr 1
  ext t
  rw [gaussianPDF, gaussianPDFReal_zero_one]

theorem gaussianReal_real_Ioi (z : ℝ) :
    (gaussianReal 0 1).real (Ioi z) = 1 - normalCdf z := by
  rw [gaussianReal_real_eq_setIntegral measurableSet_Ioi, integral_Ioi_phi]

end B0172
