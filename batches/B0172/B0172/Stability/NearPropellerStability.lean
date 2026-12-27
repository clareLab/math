module

public import B0172.Statements.Main

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def NearPropellerStability : Prop :=
  ∃ δ c ρ₁ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < ρ₁ ∧ ∀ (d k : ℕ) (ρ : ℝ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d))
    (σ : Fin 3 ↪ Fin k), 2 ≤ d → 3 ≤ k → |ρ| ≤ ρ₁ → IsPartition A → ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, v⟫ = 0 → 9 / (8 * Real.pi) - δ < ∑ i, ‖moment (A i)‖ ^ 2 →
      c * (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) ≤
        noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A

end B0172
