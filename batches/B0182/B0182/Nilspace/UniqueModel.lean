module

public import B0182.Nilspace.DynamicalCompletion
public import B0182.Nilspace.DynamicalHomogeneity
public import B0182.Nilspace.TotalDisconnectedness
public import B0182.Nilspace.CompactModel
public import B0182.HostKra.CubeSupport

@[expose] public section

namespace B0182

open B0058 MeasureTheory

variable {Γ X Z : Type} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace X] [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace.MetrizableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [AddAction Γ Z]

theorem hasCompactNilspaceModel_of_unique_completion {p k : ℕ} (hp : p.Prime)
    (ht : ∀ γ : Γ, p • γ = 0) (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ]
    (herg : Statements.IsErgodicAction Γ (μ : Measure X)) {π : X → Z} {σ : Z → X}
    (hπ : Measurable π) (hσ : Measurable σ) (hi : ∀ᵐ x ∂(μ : Measure X), σ (π x) = x)
    (he : ∀ γ : Γ, ∀ᵐ x ∂(μ : Measure X), π (γ +ᵥ x) = γ +ᵥ π x)
    (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)
    (hs : ((μ : Measure X).map π).support = Set.univ)
    (hu : let ν : Measure ((Fin (k + 1) → Bool) → X) := cubeMeasure Γ μ (k + 1)
          let S := (ν.map (cubeImage π)).support
          ∀ c ∈ S, ∀ d ∈ S, (∀ v, v ≠ 1 → c v = d v) → c = d) :
    HasCompactNilspaceModel p k Γ (μ : Measure X) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z, hd⟩ := exists_denseRange_vadd_of_full_support herg hπ he hs
  dsimp only at hu
  rw [support_map_cubeImage μ hπ he hc hs] at hu
  let N : Nilspace Z :=
    { cube := dynamicalCubes Γ
      comp_mem := fun _ hφ _ hmem => comp_mem_dynamicalCubes _ hφ hmem
      ergodic := mem_dynamicalCubes_one herg hπ he hs
      corner_completion := fun _ c h =>
        dynamicalCornerCompletion_of_unique_completion hc hu hd c h }
  have eq : ∀ n, N.cube n = dynamicalCubes Γ n := fun _ => rfl
  have hclosed := hasClosedCubes_of_dynamicalCubes eq
  have htd := totallyDisconnectedSpace_of_isWeaklyHomogeneous k Z N hclosed hu
    (isWeaklyHomogeneous_of_dynamicalCubes ht eq)
  exact ⟨Z, inferInstance, inferInstance, inferInstance, htd, inferInstance, inferInstance,
    inferInstance, inferInstance, N, π, σ, hclosed, hu, isHomogeneous_of_dynamicalCubes hp ht eq,
    fun γ => isTranslationOfHeight_of_dynamicalCubes eq γ (hc γ), hπ, hσ, hi, he⟩

end B0182
