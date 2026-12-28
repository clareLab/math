module

public import B0174.Statements.Main

@[expose] public section

namespace B0174.Statements

open Matrix

universe u

def ZkNotRankStable : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (n : ℕ) (A : Fin k → Matrix.GeneralLinearGroup (Fin n) F),
        (∀ i j, ((((A i * A j * (A i)⁻¹ * (A j)⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) - 1).rank : ℝ) < δ * n) ∧
        ∀ (n' : ℕ) (B : Fin k → Matrix.GeneralLinearGroup (Fin n') F),
          (∀ i j, B i * B j = B j * B i) →
            ∃ i, ε * n ≤ padDist (A i : Matrix (Fin n) (Fin n) F) (B i : Matrix (Fin n') (Fin n') F)

def AbelianLieNotFlexiblyStable : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (X : Fin k → Matrix (Fin n) (Fin n) F),
      (∀ i j, ((X i * X j - X j * X i).rank : ℝ) ≤ δ * n) ∧
      ∀ (n' : ℕ) (X' : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, X' i * X' j = X' j * X' i) →
        ∃ i, ε * n < padDist (X i) (X' i)

end B0174.Statements
