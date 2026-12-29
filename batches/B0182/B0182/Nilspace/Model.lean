module

public import B0182.Nilspace.Abramov
public import B0182.HostKra.Isomorphism
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

namespace B0182

open MeasureTheory B0058

def HasNilspaceModel (p k : ℕ) (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
    (_ : TopologicalSpace.MetrizableSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
    (_ : AddAction Γ Z) (N : Nilspace Z) (π : X → Z) (σ : Z → X),
    (∀ γ : Γ, B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·)) ∧
    (∀ x y : Z, x ≠ y → ∃ (Y : Type) (M : Nilspace Y) (ψ : Z → Y), Finite Y ∧
      IsLocallyConstant ψ ∧ M.IsStep k ∧ M.IsHomogeneous p ∧
      N.toCubeStructure.IsMorphism M.toCubeStructure ψ ∧ ψ x ≠ ψ y) ∧
    Measurable π ∧ Measurable σ ∧ (∀ᵐ x ∂μ, σ (π x) = x) ∧
    ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x

theorem isAbramov_of_hasNilspaceModel {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≤ p + 2)
    {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}
    [IsProbabilityMeasure μ] (h : HasNilspaceModel p k Γ μ) : Statements.IsAbramov Γ μ k := by
  obtain ⟨Z, _, _, _, _, _, _, _, N, π, σ, htrans, hsep, hπ, hσ, hσπ, hequiv⟩ := h
  have : IsProbabilityMeasure (Measure.map π μ) :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact isAbramov_of_leftInverse hπ hσ rfl hσπ hequiv
    (isAbramov_of_isTranslationOfHeight hp hk N htrans hsep (Measure.map π μ))

theorem abramovPrimeField_of_hasNilspaceModel
    (h : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), k ≤ p + 2 → ∀ (X : Type) [MeasurableSpace X]
      [AddAction (ℕ →₀ ZMod p) X] (μ : Measure X), Statements.IsSystem (ℕ →₀ ZMod p) μ →
        Statements.IsErgodicAction (ℕ →₀ ZMod p) μ →
          Statements.IsOfOrderAtMost (ℕ →₀ ZMod p) μ k → HasNilspaceModel p k (ℕ →₀ ZMod p) μ) :
    Statements.AbramovPrimeField := by
  intro p _ k hk X _ _ μ hsys herg hord
  have := hsys.isProbabilityMeasure
  exact isAbramov_of_hasNilspaceModel Fact.out hk (h p k hk X μ hsys herg hord)

end B0182
