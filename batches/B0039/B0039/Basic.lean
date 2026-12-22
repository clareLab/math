module

public import B0039.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace B0039

def HasUniformPoincareFamily : Prop :=
  ∃ (d : ℕ) (P : ℝ) (G : ℕ → RegMultigraph d), 0 < d ∧
    (∀ N : ℕ, ∃ k, N ≤ Fintype.card (G k).V) ∧
    ∀ (X : HadamardSpace) (k : ℕ), PoincareBound (G k) X P

def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def energy {V X : Type*} [Fintype V] [PseudoMetricSpace X] (μ : V × V → ℝ) (f : V → X) : ℝ :=
  ∑ x, ∑ y, μ (x, y) * dist (f x) (f y) ^ 2

noncomputable def condEntropy {V : Type*} [Fintype V] (μ : V × V → ℝ) : ℝ :=
  ∑ x, ∑ y, if (∑ y', μ (x, y')) = 0 then 0 else
    (∑ y', μ (x, y')) * Real.negMulLog (μ (x, y) / ∑ y', μ (x, y')) / Real.log 2

def EntropyEnergyComparison (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (μ α : V × V → ℝ) (β : ℝ), IsLaw μ → IsLaw α → 0 ≤ β →
    (∀ (X : HadamardSpace) (f : V → X), energy μ f ≤ β * energy α f) →
    condEntropy μ ≤ C * (1 + β) * (1 + condEntropy (fun p => (α p + α p.swap) / 2))

end B0039
