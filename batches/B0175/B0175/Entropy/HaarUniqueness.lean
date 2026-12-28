module

public import B0175.Entropy.Haar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

namespace B0175

open MeasureTheory

variable {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] [MeasurableAdd₂ Ω]

omit [AddCommGroup Ω] [MeasurableAdd₂ Ω] in
theorem ae_mem_of_measure_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set Ω}
    (hX : MeasurableSet X) (hμX : μ X = 1) : ∀ᵐ x ∂μ, x ∈ X :=
  ae_iff.2 ((prob_compl_eq_zero_iff hX).2 hμX)

theorem lintegral_measure_preimage_add {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    {X : AddSubgroup Ω} (hX : MeasurableSet (X : Set Ω)) (hμX : μ X = 1)
    (hν : ∀ y ∈ X, ν.map (· + y) = ν) {S : Set Ω} (hS : MeasurableSet S) :
    ∫⁻ x, ν ((fun y => x + y) ⁻¹' S) ∂μ = ν S := by
  have h : ∀ᵐ x ∂μ, ν ((fun y => x + y) ⁻¹' S) = ν S := by
    filter_upwards [ae_mem_of_measure_eq_one hX hμX] with x hx
    have e : (fun y => x + y) ⁻¹' S = (· + x) ⁻¹' S := by
      ext y
      simp [add_comm]
    rw [e, ← Measure.map_apply (measurable_add_const x) hS, hν x hx]
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

theorem eq_of_add_invariant {X : AddSubgroup Ω} (hX : MeasurableSet (X : Set Ω))
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ X = 1) (hνX : ν X = 1) (hμ : ∀ y ∈ X, μ.map (· + y) = μ)
    (hν : ∀ y ∈ X, ν.map (· + y) = ν) : μ = ν := by
  ext S hS
  have hS2 : MeasurableSet ((fun q : Ω × Ω => q.1 + q.2) ⁻¹' S) := measurable_add hS
  have hf : Measurable (Function.uncurry fun x y : Ω =>
      ((fun y => x + y) ⁻¹' S).indicator (1 : Ω → ENNReal) y) :=
    Measurable.indicator (measurable_const (a := (1 : ENNReal))) hS2
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := ν) hf.aemeasurable
  have e1 : ∀ x, ∫⁻ y, ((fun y => x + y) ⁻¹' S).indicator (1 : Ω → ENNReal) y ∂ν =
      ν ((fun y => x + y) ⁻¹' S) := fun x =>
    lintegral_indicator_one (measurable_const_add x hS)
  have e2 : ∀ y, ∫⁻ x, ((fun y => x + y) ⁻¹' S).indicator (1 : Ω → ENNReal) y ∂μ =
      μ ((fun x => y + x) ⁻¹' S) := by
    intro y
    have e : (fun x => ((fun y => x + y) ⁻¹' S).indicator (1 : Ω → ENNReal) y) =
        ((fun x => y + x) ⁻¹' S).indicator 1 := by
      funext x
      by_cases h : y + x ∈ S
      · have h' : y ∈ (fun z => x + z) ⁻¹' S := by simpa [add_comm] using h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem (show x ∈ (fun z => y + z) ⁻¹' S from h)]
        rfl
      · have h' : y ∉ (fun z => x + z) ⁻¹' S := by simpa [add_comm] using h
        rw [Set.indicator_of_notMem h',
          Set.indicator_of_notMem (show x ∉ (fun z => y + z) ⁻¹' S from h)]
    rw [e]
    exact lintegral_indicator_one (measurable_const_add y hS)
  simp only [e1, e2] at hswap
  rw [lintegral_measure_preimage_add hX hμX hν hS,
    lintegral_measure_preimage_add hX hνX hμ hS] at hswap
  exact hswap.symm

theorem map_addEquiv_eq {X : AddSubgroup Ω} (hX : MeasurableSet (X : Set Ω))
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hμ : ∀ y ∈ X, μ.map (· + y) = μ) (A : Ω ≃+ Ω) (hA : Measurable A)
    (hAX : ∀ x, A x ∈ X ↔ x ∈ X) : μ.map A = μ := by
  have : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  refine (eq_of_add_invariant hX hμX ?_ hμ ?_).symm
  · rw [Measure.map_apply hA hX]
    have e : A ⁻¹' (X : Set Ω) = X := by
      ext x
      exact hAX x
    rw [e, hμX]
  · intro y hy
    have hy' : A.symm y ∈ X := by
      rw [← hAX, AddEquiv.apply_symm_apply]
      exact hy
    rw [Measure.map_map (measurable_add_const y) hA]
    have e : (· + y) ∘ A = A ∘ (· + A.symm y) := by
      funext x
      simp
    rw [e, ← Measure.map_map hA (measurable_add_const _), hμ _ hy']

end B0175
