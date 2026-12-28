module

public import B0174.Statements.Main

@[expose] public section

namespace B0174.Statements

open Matrix

def HeightThresholdSharp : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
    ∃ (K : ℕ) (C : Fin 3 → Matrix (Fin K) (Fin K) ℤ),
      L < K ∧ (∀ i, IsUnit (C i) ∧ (C i).IsTotallyUnimodular) ∧
      (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) ∧
      (∀ i, B0034.Statements.graphHeight ((C i).map (algebraMap ℤ ℚ)) ≤
        (Real.log 2 / 2 + τ) * K) ∧
      ∀ (N' : ℕ) (C' : Fin 3 → Matrix (Fin N') (Fin N') ℂ), (∀ i j, C' i * C' j = C' j * C' i) →
        ∃ i, min 1 (2 * τ / Real.log (3 / 2)) / (155 * 10 ^ 15) * K ≤
          padDist ((C i).map (Int.castRingHom ℂ)) (C' i)

def LowHeightRepair : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (C : Fin r → Matrix (Fin K) (Fin K) F),
      (∀ i, IsUnit (C i)) → (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) →
      (∀ i, B0034.Statements.graphHeight (C i) ≤ (Real.log 2 / 2 + δ) * K) →
      ∃ C' : Fin r → Matrix (Fin K) (Fin K) F,
        (∀ i, IsUnit (C' i) ∧ B0034.Statements.IsMonomial (C' i)) ∧
        (∀ i j, C' i * C' j = C' j * C' i) ∧ ∀ i, ((C i - C' i).rank : ℝ) ≤ ε * K

end B0174.Statements
