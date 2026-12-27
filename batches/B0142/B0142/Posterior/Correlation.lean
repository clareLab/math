module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0142

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lintegral_mul_le_lintegral_of_superlevel [SFinite μ] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : ∀ s t : ℝ, μ {x | s < f x} * μ {x | t < g x} ≤ μ ({x | s < f x} ∩ {x | t < g x})) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) * ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ := by
  set ν : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict (Ioi 0)).prod
    ((volume : Measure ℝ).restrict (Ioi 0)) with hν
  set R : Set (α × ℝ × ℝ) := {z | z.2.1 < f z.1 ∧ z.2.2 < g z.1} with hR
  have hRm : MeasurableSet R :=
    (measurableSet_lt (measurable_fst.comp measurable_snd) (hf.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (hg.comp measurable_fst))
  have hsec : ∀ x, ∫⁻ p, R.indicator 1 (x, p) ∂ν =
      ENNReal.ofReal (f x) * ENNReal.ofReal (g x) := by
    intro x
    have e : (fun p : ℝ × ℝ ↦ R.indicator (1 : α × ℝ × ℝ → ℝ≥0∞) (x, p)) =
        (Iio (f x) ×ˢ Iio (g x)).indicator 1 := by
      funext p
      by_cases hp : p ∈ Iio (f x) ×ˢ Iio (g x)
      · rw [indicator_of_mem hp, indicator_of_mem (show (x, p) ∈ R from hp)]
        rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem (show (x, p) ∉ R from hp)]
    rw [e, lintegral_indicator_one (measurableSet_Iio.prod measurableSet_Iio), hν,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Iio_inter_Ioi, Real.volume_Ioo,
      Real.volume_Ioo, sub_zero, sub_zero]
  have hsec' : ∀ p : ℝ × ℝ, ∫⁻ x, R.indicator 1 (x, p) ∂μ =
      μ ({x | p.1 < f x} ∩ {x | p.2 < g x}) := by
    intro p
    have e : (fun x ↦ R.indicator (1 : α × ℝ × ℝ → ℝ≥0∞) (x, p)) =
        ({x | p.1 < f x} ∩ {x | p.2 < g x}).indicator 1 := by
      funext x
      by_cases hx : x ∈ {x | p.1 < f x} ∩ {x | p.2 < g x}
      · rw [indicator_of_mem hx, indicator_of_mem (show (x, p) ∈ R from hx)]
        rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, p) ∉ R from hx)]
    rw [e, lintegral_indicator_one ((measurableSet_lt measurable_const hf).inter
      (measurableSet_lt measurable_const hg))]
  have hmeas : AEMeasurable (Function.uncurry fun (x : α) (p : ℝ × ℝ) ↦
      R.indicator (1 : α × ℝ × ℝ → ℝ≥0∞) (x, p)) (μ.prod ν) :=
    (measurable_one.indicator hRm).aemeasurable
  have hlayer : ∀ {u : α → ℝ}, Measurable u → (∀ x, 0 ≤ u x) →
      ∫⁻ x, ENNReal.ofReal (u x) ∂μ = ∫⁻ s in Ioi 0, μ {x | s < u x} := fun hu hu0 ↦
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hu0) hu.aemeasurable
  have hanti : ∀ {u : α → ℝ}, Measurable u → Measurable fun s : ℝ ↦ μ {x | s < u x} := by
    intro u hu
    refine Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ ?_
    exact lt_of_le_of_lt hst hx
  calc (∫⁻ x, ENNReal.ofReal (f x) ∂μ) * ∫⁻ x, ENNReal.ofReal (g x) ∂μ
      = ∫⁻ p, μ {x | p.1 < f x} * μ {x | p.2 < g x} ∂ν := by
        rw [hlayer hf hf0, hlayer hg hg0, hν,
          lintegral_prod_mul (hanti hf).aemeasurable (hanti hg).aemeasurable]
    _ ≤ ∫⁻ p, μ ({x | p.1 < f x} ∩ {x | p.2 < g x}) ∂ν := lintegral_mono fun p ↦ h p.1 p.2
    _ = ∫⁻ p, ∫⁻ x, R.indicator 1 (x, p) ∂μ ∂ν := by simp_rw [hsec']
    _ = ∫⁻ x, ∫⁻ p, R.indicator 1 (x, p) ∂ν ∂μ := (lintegral_lintegral_swap hmeas).symm
    _ = ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ := by simp_rw [hsec]

theorem integral_mul_integral_le_of_superlevel [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (hfC : ∀ x, f x ≤ C) (hgC : ∀ x, g x ≤ C)
    (h : ∀ s t : ℝ, μ.real {x | s < f x} * μ.real {x | t < g x} ≤
      μ.real ({x | s < f x} ∩ {x | t < g x})) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ := by
  have h' : ∀ s t : ℝ, μ {x | s < f x} * μ {x | t < g x} ≤
      μ ({x | s < f x} ∩ {x | t < g x}) := by
    intro s t
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (h s t)
  have hint : ∀ {u : α → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ C * C) →
      Integrable u μ := fun hu hu0 huC ↦
    Integrable.of_bound hu.aestronglyMeasurable (C * C) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 x)]; exact huC x)
  obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hC0 : 0 ≤ C := (hf0 x₀).trans (hfC x₀)
  have hfg0 : ∀ x, 0 ≤ f x * g x := fun x ↦ mul_nonneg (hf0 x) (hg0 x)
  have hfgC : ∀ x, f x * g x ≤ C * C := fun x ↦ mul_le_mul (hfC x) (hgC x) (hg0 x) hC0
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hfC x)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgC x)
  have hfgi : Integrable (fun x ↦ f x * g x) μ := hint (hf.mul hg) hfg0 hfgC
  have hl := lintegral_mul_le_lintegral_of_superlevel hf hg hf0 hg0 h'
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
    ← ENNReal.ofReal_mul (integral_nonneg hf0)] at hl
  have e : ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ =
      ENNReal.ofReal (∫ x, f x * g x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfgi (ae_of_all _ hfg0)]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hf0 x)).symm
  rw [e] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfg0)).1 hl

end B0142
