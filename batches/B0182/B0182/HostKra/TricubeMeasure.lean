module

public import B0182.HostKra.Tricube
public import B0182.Coupling.Transport

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

variable (Γ) in
noncomputable def tricubeMeasure (n : ℕ) : Measure ((Fin n → Fin 3) → X) :=
  (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X)).map
    (fun c => c ∘ tricubeEmbedding)

instance (n : ℕ) : IsProbabilityMeasure (tricubeMeasure Γ μ n) := by
  unfold tricubeMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_comp_right _).aemeasurable).2
    inferInstance

include hE hcover

theorem map_comp_tricubeOuter (n : ℕ) :
    (tricubeMeasure Γ μ n).map (fun c => c ∘ tricubeOuter) = cubeMeasure Γ μ n := by
  rw [tricubeMeasure, Measure.map_map (measurable_comp_right _) (measurable_comp_right _)]
  exact map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover _ _ _
    isCubeMorphism_tricubeOuter tricubeEmbedding_outer_injective

theorem map_comp_tricubeMeasure_of_eq {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin 3))
    {f : (Fin n → Fin 3) → Fin n → Fin 3}
    (hi : ∀ t, f t i = σ (t i)) (hj : ∀ t j, j ≠ i → f t j = t j) :
    (tricubeMeasure Γ μ n).map (fun c => c ∘ f) = tricubeMeasure Γ μ n := by
  let p := cubeCoordinatePair (Fin.castAdd n i) (Fin.natAdd n i)
  let ν := (cubeMeasure Γ μ (n + n + 1 + 1) :
    Measure ((Fin (n + n + 1 + 1) → Bool) → X))
  let r : (Fin 3 → (Fin (n + n) → Bool) → X) → (Fin n → Fin 3) → X :=
    fun d t => d (t i) (tricubeProjection i t)
  have hr : Measurable r := Measurable.of_eval fun t =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have e : tricubeMeasure Γ μ n = ν.map (r ∘ cornerTriple) := by
    have hp : ν.map (fun c => c ∘ p) = cubeMeasure Γ μ (n + n) :=
      map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover _ _ _
        (isCubeMorphism_cubeCoordinatePair _ _) (cubeCoordinatePair_injective _ _)
    rw [tricubeMeasure, ← hp, Measure.map_map (measurable_comp_right _)
      (measurable_comp_right _)]
    exact congrArg (Measure.map · ν) (funext fun c => funext fun t =>
      comp_cubeCoordinatePair_tricubeEmbedding c i t)
  have e' : (fun c => c ∘ f) ∘ (r ∘ cornerTriple) =
      r ∘ fun c => cornerTriple c ∘ σ := by
    funext c t
    change cornerTriple c (f t i) (tricubeProjection i (f t)) =
      cornerTriple c (σ (t i)) (tricubeProjection i t)
    rw [hi, tricubeProjection_eq (hj t)]
  have hm : Measurable fun c : (Fin (n + n + 1 + 1) → Bool) → X => cornerTriple c ∘ σ :=
    (measurable_comp_right σ).comp measurable_cornerTriple
  rw [e, Measure.map_map (measurable_comp_right _) (hr.comp measurable_cornerTriple), e',
    ← Measure.map_map hr hm, ← Measure.map_map hr measurable_cornerTriple]
  exact congrArg (Measure.map r) (map_comp_perm_cornerTriple μ E hE hcover _ σ)

theorem map_comp_tricubePermutation (n : ℕ) (σ : Fin n → Equiv.Perm (Fin 3)) :
    (tricubeMeasure Γ μ n).map (fun c => c ∘ tricubePermutation σ) = tricubeMeasure Γ μ n := by
  let f (s : Finset (Fin n)) (t : Fin n → Fin 3) (i : Fin n) :=
    if i ∈ s then σ i (t i) else t i
  have aux (s : Finset (Fin n)) :
      (tricubeMeasure Γ μ n).map (fun c => c ∘ f s) = tricubeMeasure Γ μ n := by
    induction s using Finset.induction_on with
    | empty =>
      have h : (fun c : (Fin n → Fin 3) → X => c ∘ f ∅) = id := by
        funext c t
        exact congrArg c (funext fun i => by simp [f])
      rw [h, Measure.map_id]
    | @insert i s hi ih =>
      have hf : f (insert i s) = f s ∘ f {i} := by
        funext t j
        by_cases h : j = i
        · simp [f, h, hi]
        · simp [f, h]
      rw [hf]
      exact map_comp_comp_eq ih (map_comp_tricubeMeasure_of_eq μ E hE hcover i (σ i)
        (f := f {i}) (fun t => by simp [f]) fun t j h => by simp [f, h])
  have e : tricubePermutation σ = f Finset.univ := by
    funext t i
    simp [tricubePermutation, f]
  rw [e]
  exact aux _

end B0182
