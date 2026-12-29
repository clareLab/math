module

public import B0182.HostKra.FourierDependence
public import B0182.Coupling.ConditionalIndependence

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace Filter

section Projection

variable {Ω : Type*} {A B C : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {ν : Measure Ω} [IsFiniteMeasure ν]

theorem aestronglyMeasurable_condExp_indicator_of_reverse (hA : A ≤ mΩ)
    (hB : B ≤ A) (hC : C ≤ mΩ)
    (h : ∀ s, MeasurableSet[A] s → ν⟦s | C⟧ =ᵐ[ν] ν⟦s | B⟧)
    {t : Set Ω} (ht : MeasurableSet[C] t) : AEStronglyMeasurable[B] (ν⟦t | A⟧) ν := by
  have ht' := hC t ht
  have hi : Integrable (t.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator ht'
  refine ⟨ν⟦t | B⟧, stronglyMeasurable_condExp, ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hA hi
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.mono hB).aestronglyMeasurable).symm
  have hs' := hA s hs
  have e := setIntegral_condExp_eq_integral_condExp_indicator hC hi hs'
  rw [condExp_of_stronglyMeasurable hC (stronglyMeasurable_const.indicator ht) hi] at e
  rw [setIntegral_condExp_eq_integral_condExp_indicator (hB.trans hA) hi hs', e]
  refine integral_congr_ae ?_
  filter_upwards [h s hs] with x hx
  rw [hx]

end Projection

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_indicator_maximal (d : ℕ) {n : ℕ} (v : Fin n → Bool)
    (hd : vertexWeight v = d + 1) {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hv : v ∉ S)
    (hl : Set.Iio v ⊆ S) {s : Set ((Fin n → Bool) → X)}
    (h : MeasurableSet[coordinateSigma {v}] s) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    ν⟦s | coordinateSigma S⟧ =ᵐ[ν] ν⟦s | @coordinateSigma _ X (fourierSigma Γ μ d) {v}⟧ := by
  intro ν
  rw [coordinateSigma_singleton] at h
  obtain ⟨U, hU, rfl⟩ := h
  let a := U.indicator (fun _ => (1 : ℝ))
  have ha : Measurable a := measurable_const.indicator hU
  have ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1 := fun x => by
    by_cases hx : x ∈ U <;> simp [a, hx]
  have hp : Measurable fun c : (Fin n → Bool) → X => c v := measurable_pi_apply _
  have he : ν.map (fun c => c v) = (μ : Measure X) := map_eval_cubeMeasure Γ μ n v
  have hi : Integrable a (ν.map (fun c => c v)) := by
    rw [he]
    exact (integrable_const 1).indicator hU
  have hc := condExp_comp_comap_ae_eq (μ := ν) hp (fourierSigma_le Γ μ d) hi
  rw [he] at hc
  rw [indicator_preimage_one, @coordinateSigma_singleton _ X (fourierSigma Γ μ d)]
  exact (condExp_cubeMeasure_of_maximal_eq_fourierSigma μ E hE hcover v hd hs hv hl ha ha1).trans
    hc.symm

theorem aestronglyMeasurable_condExp_indicator_maximal {n d : ℕ} (v : Fin n → Bool)
    (hd : vertexWeight v = d + 1) {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hv : v ∉ S)
    (hl : Set.Iio v ⊆ S) {s : Set ((Fin n → Bool) → X)}
    (h : MeasurableSet[coordinateSigma {v}] s) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    AEStronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ d) (Set.Iio v)]
      (ν⟦s | coordinateSigma S⟧) ν := by
  rw [coordinateSigma_singleton] at h
  obtain ⟨U, hU, rfl⟩ := h
  intro ν
  rw [indicator_preimage_one]
  refine aestronglyMeasurable_condExp_maximal_fourierSigma μ E hE hcover v hd hs hv hl
    (measurable_const.indicator hU) fun x => ?_
  by_cases hx : x ∈ U <;> simp [hx]

end B0182
