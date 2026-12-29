module

public import B0182.Nilspace.Model
public import B0182.Nilspace.Profinite

@[expose] public section

namespace B0182

open MeasureTheory B0058

def HasCompactNilspaceModel (p k : ℕ) (Γ : Type*) {X : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
    (_ : TotallyDisconnectedSpace Z) (_ : TopologicalSpace.MetrizableSpace Z)
    (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : AddAction Γ Z) (N : Nilspace Z)
    (π : X → Z) (σ : Z → X), HasClosedCubes N ∧ N.IsStep k ∧ N.IsHomogeneous p ∧
    (∀ γ : Γ, B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·)) ∧
    Measurable π ∧ Measurable σ ∧ (∀ᵐ x ∂μ, σ (π x) = x) ∧
    ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x

theorem hasNilspaceModel_of_hasCompactNilspaceModel {p : ℕ} (hp : p.Prime) {k : ℕ}
    {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}
    (h : HasCompactNilspaceModel p k Γ μ) : HasNilspaceModel p k Γ μ := by
  obtain ⟨Z, _, _, _, _, _, _, _, _, N, π, σ, hc, hk, hhom, htrans, hπ, hσ, hσπ, hequiv⟩ := h
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, N, π, σ, htrans,
    fun x y hxy => exists_separating_of_isHomogeneous hp hc hk hhom hxy, hπ, hσ, hσπ, hequiv⟩

theorem abramovPrimeField_of_hasCompactNilspaceModel
    (h : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), k ≤ p + 2 → ∀ (X : Type) [MeasurableSpace X]
      [AddAction (ℕ →₀ ZMod p) X] (μ : Measure X), Statements.IsSystem (ℕ →₀ ZMod p) μ →
        Statements.IsErgodicAction (ℕ →₀ ZMod p) μ →
          Statements.IsOfOrderAtMost (ℕ →₀ ZMod p) μ k →
            HasCompactNilspaceModel p k (ℕ →₀ ZMod p) μ) :
    Statements.AbramovPrimeField :=
  abramovPrimeField_of_hasNilspaceModel fun p _ k hk X _ _ μ hsys herg hord =>
    hasNilspaceModel_of_hasCompactNilspaceModel Fact.out (h p k hk X μ hsys herg hord)

end B0182
