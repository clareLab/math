module

public import B0156.Statements.Main

@[expose] public section

namespace B0156

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

def PositiveDefiniteAboveThreshold : Prop :=
  ∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 → ∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
    DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w₀ T) →
    ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ 1

def PositiveDefiniteBelowThreshold : Prop :=
  ∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2 → ∀ n : ℕ, 2 ≤ n →
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧ ∀ w, IsSparsifier M H 1 w ε →
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) * ((n / 2 : ℕ) : ℝ) ≤
        (supportCard H w : ℝ)

def PositiveDefiniteUpperBound : Prop :=
  ∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    ∀ (n : ℕ) (H : Finset (Fin n × Fin n)), DistinctPairs H →
    ∀ w₀ : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w₀ T) →
    ∃ w, IsSparsifier M H w₀ w ε ∧ (supportCard H w : ℝ) ≤ ⌈3 * (b / a) * (n + 3) / ε ^ 2⌉

def ProductAboveThreshold : Prop :=
  ∀ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b ε : ℝ), p ≠ 0 → B.PosDef →
    ExtremeEigenvalues B a b → 0 < ε → ε < 1 → (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 →
    ∀ n : ℕ, 2 ≤ n → ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} :
      Set TwoQubitMatrix),
    (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
      (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ n) ∧
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
      ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w

def ProductBelowThreshold : Prop :=
  ∀ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b ε : ℝ), p ≠ 0 → B.PosSemidef →
    B ≠ 0 → ExtremeEigenvalues B a b → 0 < ε → ε < 1 → (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2 →
    ∀ n : ℕ, 2 ≤ n → ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} :
      Set TwoQubitMatrix),
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧ ∀ w, IsSparsifier M H 1 w ε →
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) *
          (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (supportCard H w : ℝ)

def EntangledRangeSparsification : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M.det = 0 → HasEntangledRange M →
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∃ w, IsSparsifier M H 1 w ε ∧
        (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2) ∧
      (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
        (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧
          (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2) ∧
      ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
        ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w

def TwoQubitRangeClassification : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 →
    (M.PosDef ∨ IsLeftProduct M ∨ IsRightProduct M ∨ (M.det = 0 ∧ HasEntangledRange M)) ∧
    (HasEntangledRange M → ¬ IsLeftProduct M ∧ ¬ IsRightProduct M)

end B0156
