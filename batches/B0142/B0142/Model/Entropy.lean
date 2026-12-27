module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

namespace B0142

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}

theorem klDiv_withDensity_left (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    [IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f y))] :
    klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) ν =
      ∫⁻ y, ENNReal.ofReal (klFun (f y)) ∂ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ((Measure.rnDeriv_withDensity ν hf.ennreal_ofReal).mono
    fun y hy ↦ ?_)
  beta_reduce at hy ⊢
  rw [hy, ENNReal.toReal_ofReal (hf0 y)]

theorem klDiv_withDensity_right (hf : Measurable f) (hf0 : ∀ y, 0 < f y)
    [IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f y))] :
    klDiv ν (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) =
      ∫⁻ y, ENNReal.ofReal (f y - 1 - log (f y)) ∂ν := by
  have hne : ∀ᵐ y ∂ν, ENNReal.ofReal (f y) ≠ 0 :=
    ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (hf0 y)).ne'
  have hac : ν ≪ ν.withDensity fun y ↦ ENNReal.ofReal (f y) :=
    withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable hne
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn := Measure.rnDeriv_withDensity_right ν ν hf.ennreal_ofReal.aemeasurable hne
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hself := Measure.rnDeriv_self ν
  have hrn' : ∀ᵐ y ∂ν, ENNReal.ofReal (klFun (ν.rnDeriv
      (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) y).toReal) = ENNReal.ofReal (klFun (f y)⁻¹) := by
    filter_upwards [hrn, hself] with y h1 h2
    rw [h1, h2, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hf0 y).le]
  have hm : Measurable fun y ↦ ENNReal.ofReal (klFun (f y)⁻¹) :=
    (measurable_klFun.comp hf.inv).ennreal_ofReal
  rw [lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le hrn'),
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hm]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hf0 y).le]
  congr 1
  have h := (hf0 y).ne'
  rw [klFun_apply, log_inv]
  field_simp
  ring

end B0142
