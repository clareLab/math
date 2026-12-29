module

public import B0182.Nilspace.OrbitGeneration
public import B0182.HostKra.SupportCompletion

@[expose] public section

namespace B0182

open B0058 MeasureTheory MeasurableSpace

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X] [AddAction Γ X]

def invariantSets (H : AddSubgroup Γ) (μ : Measure X) : Set (Set X) :=
  {A | MeasurableSet A ∧ ∀ γ ∈ H, (γ +ᵥ ·) ⁻¹' A =ᵐ[μ] A}

theorem generateFrom_invariantSets_of_coprime [StandardBorelSpace X] [Nonempty X]
    [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ]
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ, ∃ n, γ ∈ E n) (herg : Statements.IsErgodicAction Γ (μ : Measure X))
    {k : ℕ} (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k)
    (H K : AddSubgroup Γ) {a b : ℕ} [NeZero a] [NeZero b] (hab : Nat.Coprime a b)
    (ha : ∀ γ ∈ H, a • γ = 0) (hb : ∀ γ ∈ K, b • γ = 0)
    (A : Set X) (hA : MeasurableSet A) :
    ∃ B, MeasurableSet[generateFrom (invariantSets H (μ : Measure X) ∪
      invariantSets K (μ : Measure X))] B ∧ A =ᵐ[(μ : Measure X)] B := by
  obtain ⟨π, σ, hπ, hσ, hi, he, hcoord, hs⟩ :=
    exists_equivariant_cornerSupport μ E hE hcover hord
  let Z := cornerSupport Γ μ (k + 1)
  have hc := continuous_vadd_cornerSupport (Γ := Γ) μ (k + 1)
  have hu := eq_of_mem_support_cubeImage μ E hE hcover herg π hπ hcoord
  dsimp only at hu
  rw [support_map_cubeImage μ hπ he hc hs] at hu
  obtain ⟨z, hd⟩ := exists_denseRange_vadd_of_full_support herg hπ he hs
  let N : Nilspace Z :=
    { cube := dynamicalCubes Γ
      comp_mem := fun _ hφ _ hmem => comp_mem_dynamicalCubes _ hφ hmem
      ergodic := mem_dynamicalCubes_one herg hπ he hs
      corner_completion := fun _ c h =>
        dynamicalCornerCompletion_of_unique_completion hc hu hd c h }
  have eq : ∀ n, N.cube n = dynamicalCubes Γ n := fun _ => rfl
  have hk : N.IsStep k := hu
  let G := generateFrom (invariantSets H (μ : Measure X) ∪ invariantSets K (μ : Measure X))
  let : MeasurableSpace X := mX
  have hsat (L : AddSubgroup Γ) (U : Set Z) (hU : IsOpen U) :
      π ⁻¹' orbitSaturation L U ∈ invariantSets L (μ : Measure X) := by
    refine ⟨hπ (isOpen_orbitSaturation hc L hU).measurableSet, fun γ hγ => ?_⟩
    filter_upwards [he γ] with x hx
    change π (γ +ᵥ x) ∈ orbitSaturation L U ↔ π x ∈ orbitSaturation L U
    rw [hx]
    exact Set.ext_iff.1 (orbitSaturation_vadd L U γ hγ) (π x)
  refine ⟨π ⁻¹' (σ ⁻¹' A), ?_, ?_⟩
  · have hM : MeasurableSet[G.map π] (σ ⁻¹' A) :=
      measurableSet_of_orbitSaturation (M := G.map π) hc eq hk H K hab ha hb
        (fun U hU => show MeasurableSet[G] (π ⁻¹' orbitSaturation H U) from
          measurableSet_generateFrom (Or.inl (hsat H U hU)))
        (fun U hU => show MeasurableSet[G] (π ⁻¹' orbitSaturation K U) from
          measurableSet_generateFrom (Or.inr (hsat K U hU))) (hσ hA)
    exact hM
  · filter_upwards [hi] with x hx
    change x ∈ A ↔ σ (π x) ∈ A
    rw [hx]

end B0182
