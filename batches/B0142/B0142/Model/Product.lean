module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem indepFun_snd_fst {β E : Type*} [MeasurableSpace β] [MeasurableSpace E]
    (μ : Measure β) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.snd Prod.fst (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    measurable_fst.aemeasurable]
  have h : (fun p : β × E ↦ (p.2, p.1)) = Prod.swap := rfl
  rw [h, Measure.prod_swap, Measure.map_snd_prod, Measure.map_fst_prod]
  simp

theorem exists_label_gaussian {β : Type} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → β) (G : Ω → EuclideanSpace ℝ (Fin d)), Measurable B ∧ Measurable G ∧
      (∀ s, MeasurableSet s → P (B ⁻¹' s) = μ s) ∧
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧ IndepFun G B P := by
  refine ⟨β × EuclideanSpace ℝ (Fin d), inferInstance,
    μ.prod (stdGaussian (EuclideanSpace ℝ (Fin d))), inferInstance, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, fun s hs ↦ ?_, ?_, indepFun_snd_fst _ _⟩
  · rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

noncomputable def uniformFinTwo : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure uniformFinTwo := by
  constructor
  simp only [uniformFinTwo, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem uniformFinTwo_zero : uniformFinTwo {0} = 2⁻¹ := by
  simp [uniformFinTwo]

theorem exists_uniform_label_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable B ∧ Measurable G ∧
      P (B ⁻¹' {0}) = 2⁻¹ ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧
      IndepFun G B P := by
  obtain ⟨Ω, hΩ, P, hP, B, G, hB, hG, hlaw, hGl, hind⟩ := exists_label_gaussian uniformFinTwo 1
  exact ⟨Ω, hΩ, P, hP, B, G, hB, hG, by rw [hlaw _ (measurableSet_singleton 0),
    uniformFinTwo_zero], hGl, hind⟩

end B0142
