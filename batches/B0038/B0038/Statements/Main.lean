module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0038.Statements

universe u

/-- R0087 Almost commuting pairs of square matrices over every field are close in rank to commuting
  pairs, uniformly in the field and the size, keeping invertibility: for every real number ε > 0
  there is a real number δ > 0 such that for every field k, every natural number n and all n × n
  matrices A and B over k with rank(AB − BA) < δn there are n × n matrices A′ and B′ over k with
  A′B′ = B′A′, rank(A − A′) < εn and rank(B − B′) < εn, where A′ is invertible whenever A is and
  B′ is invertible whenever B is -/
def CommutingPairsRankStable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (k : Type u) [Field k] (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')

end B0038.Statements
