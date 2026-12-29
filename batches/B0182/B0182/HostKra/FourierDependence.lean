module

public import B0182.HostKra.FourierIndependence
public import B0182.HostKra.FourierFiltration

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem aestronglyMeasurable_fourierSigma_top (d : ℕ) {a : X → ℝ}
    (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    let t := fun _ : Fin (d + 1) => true
    let ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))
    AEStronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ d) (Set.Iio t)]
      (fun c => ((μ : Measure X)[a | fourierSigma Γ μ d]) (c t)) ν := by
  intro t ν
  let T := Set.Iio t
  let A := fun c : (Fin (d + 1) → Bool) → X => a (c t)
  let b := (μ : Measure X)[a | fourierSigma Γ μ d]
  let F := @coordinateSigma (Fin (d + 1) → Bool) X (fourierSigma Γ μ d) Set.univ
  have ht : vertexWeight t = d + 1 := by simp [vertexWeight, t]
  have h : ν[A | coordinateSigma T] =ᵐ[ν] fun c => b (c t) :=
    condExp_cubeMeasure_of_maximal_eq_fourierSigma μ E hE hcover t ht (IsLowerSet.Iio t)
      (lt_irrefl t) Set.Subset.rfl ha ha1
  have hb : StronglyMeasurable[F] (fun c : (Fin (d + 1) → Bool) → X => b (c t)) :=
    stronglyMeasurable_condExp.comp_measurable
      (@measurable_coordinateSigma_apply _ X (fourierSigma Γ μ d) _ t (Set.mem_univ _))
  have hi : Integrable (fun c => b (c t)) ν := integrable_condExp.congr h
  have hF : F ≤ MeasurableSpace.pi :=
    coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _
  have e := condExp_coordinateSigma_fourierSigma μ E hE hcover d T
    (f := ν[A | coordinateSigma T]) stronglyMeasurable_condExp integrable_condExp
  have he : ν[ν[A | coordinateSigma T] | F] =ᵐ[ν] fun c => b (c t) := by
    refine (condExp_congr_ae h).trans ?_
    rw [condExp_of_stronglyMeasurable hF hb hi]
  exact ⟨_, stronglyMeasurable_condExp, he.symm.trans e⟩

theorem aestronglyMeasurable_fourierSigma_Iio {n d : ℕ} (v : Fin n → Bool)
    (hd : vertexWeight v = d + 1) {a : X → ℝ} (ha : Measurable a)
    (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    AEStronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ d) (Set.Iio v)]
      (fun c => ((μ : Measure X)[a | fourierSigma Γ μ d]) (c v))
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  have hex := exists_cubeMorphism_Iic v
  rw [hd] at hex
  obtain ⟨φ, hm, hi, -, ht, hr⟩ := hex
  let t := fun _ : Fin (d + 1) => true
  have he : Set.Iio t = {t}ᶜ := by
    ext w
    exact ⟨fun h => (Set.mem_Iio.1 h).ne, fun h => lt_of_le_of_ne le_top h⟩
  have hp : MeasurePreserving (fun c => c ∘ φ)
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) :=
    ⟨measurable_comp_right _, map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n _ φ hm hi⟩
  obtain ⟨g, hg, heg⟩ := aestronglyMeasurable_fourierSigma_top μ E hE hcover d ha ha1
  refine ⟨fun c => g (c ∘ φ), hg.comp_measurable ?_, ?_⟩
  · rw [measurable_iff_comap_le, @comap_coordinateSigma _ _ X (fourierSigma Γ μ d),
      he, hr]
  · filter_upwards [hp.quasiMeasurePreserving.ae heg] with c hc
    simpa only [Function.comp_apply, ht] using hc

theorem aestronglyMeasurable_condExp_maximal_fourierSigma {n d : ℕ} (v : Fin n → Bool)
    (hd : vertexWeight v = d + 1) {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hv : v ∉ S)
    (hl : Set.Iio v ⊆ S) {a : X → ℝ} (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    AEStronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ d) (Set.Iio v)]
      (ν[fun c => a (c v) | coordinateSigma S]) ν :=
  (aestronglyMeasurable_fourierSigma_Iio μ E hE hcover v hd ha ha1).congr
    (condExp_cubeMeasure_of_maximal_eq_fourierSigma μ E hE hcover v hd hs hv hl ha ha1).symm

end B0182
