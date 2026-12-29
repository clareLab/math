module

public import B0182.Nilspace.UniqueModel
public import B0182.HostKra.OrderZero
public import B0182.HostKra.CornerSupport
public import B0182.Range.ErgodicTorsionOne
public import B0182.Correspondence.PrimeField

@[expose] public section

namespace B0182

open MeasureTheory

def CubeSupportUniqueness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → k ≤ p + 2 → ∀ (X : Type) [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [AddAction (ℕ →₀ ZMod p) X]
    [MeasurableConstVAdd (ℕ →₀ ZMod p) X] (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure (ℕ →₀ ZMod p) X μ],
      Statements.IsErgodicAction (ℕ →₀ ZMod p) (μ : Measure X) →
      Statements.IsOfOrderAtMost (ℕ →₀ ZMod p) (μ : Measure X) k →
      ∀ π : X → cornerSupport (ℕ →₀ ZMod p) μ (k + 1), Measurable π →
        (∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates (ℕ →₀ ZMod p) μ (k + 1) x) →
        let ν : Measure ((Fin (k + 1) → Bool) → X) := cubeMeasure (ℕ →₀ ZMod p) μ (k + 1)
        let S := (ν.map (cubeImage π)).support
        ∀ c ∈ S, ∀ d ∈ S, (∀ v, v ≠ 1 → c v = d v) → c = d

theorem abramovPrimeField_of_cubeSupportUniqueness (h : CubeSupportUniqueness) :
    Statements.AbramovPrimeField := by
  intro p hp k hk X _ _ μ hsys herg hord
  let : ∀ n, Fintype (supportedBelow p n) := fun n =>
    @Fintype.ofFinite _ (finite_supportedBelow p n)
  have hm : Monotone (supportedBelow p) := fun _ _ hle => supportedBelow_mono hle
  rcases Nat.lt_or_ge k 2 with hk' | hk'
  · interval_cases k
    · exact isAbramov_zero_of_isSystem hsys herg hord _ hm exists_mem_supportedBelow
    · exact isAbramov_one_of_isSystem p hsys herg hord
  have := hsys.standardBorelSpace
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have : Nonempty X := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  have : VAddInvariantMeasure (ℕ →₀ ZMod p) X ν := hsys.vaddInvariantMeasure
  obtain ⟨π, σ, hπ, hσ, hi, he, hcoord, hs⟩ :=
    exists_equivariant_cornerSupport ν _ hm exists_mem_supportedBelow hord
  have ht (γ : ℕ →₀ ZMod p) : p • γ = 0 := by
    ext i
    simp
  refine isAbramov_of_hasNilspaceModel hp.out hk
    (hasNilspaceModel_of_hasCompactNilspaceModel hp.out ?_)
  exact hasCompactNilspaceModel_of_unique_completion hp.out ht ν herg hπ hσ hi he
    (continuous_vadd_cornerSupport ν _) hs (h p k hk' hk X ν herg hord π hπ hcoord)

theorem strongInversePrimeField_of_cubeSupportUniqueness (h : CubeSupportUniqueness) :
    Statements.StrongInversePrimeField :=
  strongInversePrimeField_of_abramovPrimeField (abramovPrimeField_of_cubeSupportUniqueness h)

end B0182
