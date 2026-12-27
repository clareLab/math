module

public import B0142.OneDim.Normal
public import B0142.Statements.Main
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem gaussianReal_Iic_shift (m x : ℝ) :
    gaussianReal m 1 (Iic x) = ENNReal.ofReal (normalCDF (x - m)) := by
  have h : (gaussianReal 0 1).map (· + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const]
    simp
  rw [← h, Measure.map_apply (measurable_add_const m) measurableSet_Iic, ← gaussianReal_Iic]
  congr 1
  ext t
  simp [le_sub_iff_add_le]

theorem gaussianReal_real_Iic (m x : ℝ) :
    (gaussianReal m 1).real (Iic x) = normalCDF (x - m) := by
  rw [measureReal_def, gaussianReal_Iic_shift, ENNReal.toReal_ofReal (normalCDF_nonneg _)]

theorem gaussianReal_real_Ioi (m x : ℝ) :
    (gaussianReal m 1).real (Iic x)ᶜ = 1 - normalCDF (x - m) := by
  rw [probReal_compl_eq_one_sub measurableSet_Iic, gaussianReal_real_Iic]

theorem gaussianPDF_le_of_le {m₁ m₂ x : ℝ} (hm : m₂ ≤ m₁) (hx : x ≤ (m₁ + m₂) / 2) :
    gaussianPDF m₁ 1 x ≤ gaussianPDF m₂ 1 x := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  have : 0 ≤ (m₁ - m₂) * ((m₁ + m₂) - 2 * x) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem gaussianPDF_le_of_ge {m₁ m₂ x : ℝ} (hm : m₂ ≤ m₁) (hx : (m₁ + m₂) / 2 ≤ x) :
    gaussianPDF m₂ 1 x ≤ gaussianPDF m₁ 1 x := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  have : 0 ≤ (m₁ - m₂) * (2 * x - (m₁ + m₂)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem isHahnDecomposition_gaussianReal {m₁ m₂ : ℝ} (hm : m₂ ≤ m₁) :
    IsHahnDecomposition (gaussianReal m₁ 1) (gaussianReal m₂ 1) (Iic ((m₁ + m₂) / 2)) := by
  refine ⟨measurableSet_Iic, ?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
      restrict_withDensity measurableSet_Iic, restrict_withDensity measurableSet_Iic]
    exact withDensity_mono ((ae_restrict_iff' measurableSet_Iic).2
      (ae_of_all _ fun x hx ↦ gaussianPDF_le_of_le hm hx))
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
      restrict_withDensity measurableSet_Iic.compl, restrict_withDensity measurableSet_Iic.compl]
    exact withDensity_mono ((ae_restrict_iff' measurableSet_Iic.compl).2
      (ae_of_all _ fun x hx ↦ gaussianPDF_le_of_ge hm (le_of_lt (not_le.1 hx))))

theorem totalVariation_gaussianReal_of_le {m₁ m₂ : ℝ} (hm : m₂ ≤ m₁) :
    totalVariation (gaussianReal m₁ 1) (gaussianReal m₂ 1) =
      2 * normalCDF ((m₁ - m₂) / 2) - 1 := by
  unfold totalVariation
  rw [(isHahnDecomposition_gaussianReal hm).tvDist_eq, gaussianReal_real_Iic,
    gaussianReal_real_Iic, gaussianReal_real_Ioi, gaussianReal_real_Ioi]
  have h1 : (m₁ + m₂) / 2 - m₂ = (m₁ - m₂) / 2 := by ring
  have h2 : (m₁ + m₂) / 2 - m₁ = -((m₁ - m₂) / 2) := by ring
  rw [h1, h2, normalCDF_neg]
  ring

theorem totalVariation_gaussianReal (m₁ m₂ : ℝ) :
    totalVariation (gaussianReal m₁ 1) (gaussianReal m₂ 1) =
      2 * normalCDF (|m₁ - m₂| / 2) - 1 := by
  rcases le_total m₂ m₁ with h | h
  · rw [totalVariation_gaussianReal_of_le h, abs_of_nonneg (by linarith)]
  · unfold totalVariation
    rw [tvDist_comm]
    have := totalVariation_gaussianReal_of_le h
    unfold totalVariation at this
    rw [this, abs_of_nonpos (by linarith), neg_sub]

end B0142
