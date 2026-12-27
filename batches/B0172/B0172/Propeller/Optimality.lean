module

public import B0172.Statements.Main

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def PropellerEquality : Prop :=
  ∀ (n k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))), IsPartition A →
    (∑ i, ‖moment (A i)‖ ^ 2 ≤ 9 / (8 * Real.pi)) ∧
    (∑ i, ‖moment (A i)‖ ^ 2 = 9 / (8 * Real.pi) →
      2 ≤ n ∧ ∃ (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k),
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
        ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] propeller u v σ i)

end B0172
