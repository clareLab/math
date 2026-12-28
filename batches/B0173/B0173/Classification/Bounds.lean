module

public import B0173.Statements.Main

@[expose] public section

namespace B0173

open Matrix B0118
open scoped ComplexOrder Kronecker

namespace Statements

def PositiveDefiniteClassification : Prop :=
  ∀ M : TwoQubitMatrix, M.PosDef → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (threshold (conditionNumber M) ≤ ε → ∀ n : ℕ, 2 ≤ n → sparsificationNumber M n ε = 1) ∧
    (ε < threshold (conditionNumber M) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * n ≤ sparsificationNumber M n ε ∧ (sparsificationNumber M n ε : ℝ) ≤ C * n)

def RankOneProductClassification : Prop :=
  ∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → P.rank = 1 →
    B.PosSemidef → B ≠ 0 → (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (B.PosDef → threshold (conditionNumber B) ≤ ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ n : ℕ, 2 ≤ n → c * n ≤ sparsificationNumber M n ε ∧
          (sparsificationNumber M n ε : ℝ) ≤ C * n) ∧
      ((¬ B.PosDef ∨ ε < threshold (conditionNumber B)) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ n : ℕ, 2 ≤ n → c * n ^ 2 ≤ sparsificationNumber M n ε ∧
          (sparsificationNumber M n ε : ℝ) ≤ C * n ^ 2)

def EntangledRangeClassification : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ¬ M.PosDef →
    (¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * n ≤ sparsificationNumber M n ε ∧
        (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2

def ExplicitClassification : Prop :=
  (∀ M : TwoQubitMatrix, M.PosDef → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 2 ≤ n →
    let α := minEigenvalue M
    let β := maxEigenvalue M
    let D := (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2
    (sparsificationNumber M n ε : ℝ) ≤ ⌈7200 * (β / α) * n / ε ^ 2⌉₊ ∧
      (ε < threshold (β / α) →
        ⌈D / (D + 2 * ε * α * β) * (n / 2 : ℕ)⌉₊ ≤ sparsificationNumber M n ε)) ∧
  (∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → P.rank = 1 →
    B.PosSemidef → B ≠ 0 → (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ n : ℕ, 2 ≤ n →
    let α := minEigenvalue B
    let β := maxEigenvalue B
    let D := (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2
    (B.PosDef → threshold (β / α) ≤ ε →
      n / 2 ≤ sparsificationNumber M n ε ∧ sparsificationNumber M n ε ≤ n) ∧
    ((¬ B.PosDef ∨ ε < threshold (β / α)) →
      ⌈D / (D + 2 * ε * α * β) * (n ^ 2 / 4 : ℕ)⌉₊ ≤ sparsificationNumber M n ε ∧
        sparsificationNumber M n ε ≤ n * (n - 1))) ∧
  (∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ¬ M.PosDef →
    (¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 2 ≤ n →
      n / 2 ≤ sparsificationNumber M n ε ∧
        (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2)

def LinearNonRedundancyQuadraticSparsification : Prop :=
  ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef → P.rank = 1 → ∀ n : ℕ, 2 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 3 / 5 →
      nonRedundancyNumber (P ⊗ₖ diagonal ![1, 2]) n = n ∧
        ⌈(3 - 5 * ε) / (3 - ε) * (n ^ 2 / 4 : ℕ)⌉₊ ≤
          sparsificationNumber (P ⊗ₖ diagonal ![1, 2]) n ε

def SparsificationVersusNonRedundancy : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 →
    let N : Prop := (M.PosDef ∧ ε < threshold (conditionNumber M)) ∨
      ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
        (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B)
    (M.PosDef → ∀ n : ℕ, 2 ≤ n → nonRedundancyNumber M n = 1) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        (sparsificationNumber M n ε : ℝ) ≤ C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n) ↔
      ¬ N) ∧
    (N → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * n * nonRedundancyNumber M n ≤ sparsificationNumber M n ε)

def BoundedFieldExclusionComparison : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ (n : ℕ) (u w : Matrix (Fin n) (Fin n) ℝ), IsWeight u → IsWeight w →
    (laplacian w - laplacian u).PosSemidef → ∀ s : Fin n → ℝ, (∀ i, 1 ≤ s i ∧ s i ≤ K) →
    ∀ ψ : (Fin n → Fin 2) → ℂ,
      ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) ≤
        comparisonConstant K * ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0)

end Statements

end B0173
