module

public import B0182.Coupling.ConditionalExpectation

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

theorem setIntegral_condExp_eq_integral_condExp_indicator (hm : m₁ ≤ mΩ)
    {f : Ω → ℝ} (hf : Integrable f μ) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ x in s, (μ[f | m₁]) x ∂μ = ∫ x, (μ⟦s | m₁⟧) x * f x ∂μ := by
  rw [setIntegral_eq_integral_indicator_one_mul hs,
    integral_mul_condExp_eq_integral_condExp_mul hm
      (integrable_indicator_one_mul hs integrable_condExp) ((integrable_const 1).indicator hs),
    integral_mul_eq_integral_mul_condExp hm stronglyMeasurable_condExp
      (integrable_condExp_indicator_mul m₁ s hf) hf]

theorem condExp_condExp_comm_of_aestronglyMeasurable (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : ∀ g : Ω → ℝ, StronglyMeasurable[m₂] g → Integrable g μ →
      AEStronglyMeasurable[m₂] (μ[g | m₁]) μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[μ[f | m₂] | m₁] =ᵐ[μ] μ[μ[f | m₁] | m₂] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₂ integrable_condExp
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (h _ stronglyMeasurable_condExp integrable_condExp)
  have hs' := hm₂ s hs
  have hp := h _ (stronglyMeasurable_const.indicator hs) ((integrable_const 1).indicator hs')
  have e := condExp_mul_of_aestronglyMeasurable_left hp
    (integrable_condExp_indicator_mul m₁ s hf) hf
  rw [setIntegral_condExp_eq_integral_condExp_indicator hm₁ integrable_condExp hs',
    setIntegral_condExp_eq_integral_condExp_indicator hm₁ hf hs']
  exact (integral_congr_ae e).symm.trans (integral_condExp hm₂)

end B0182
