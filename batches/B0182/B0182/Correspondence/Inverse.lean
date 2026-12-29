module

public import B0182.Correspondence.Approximation
public import B0182.Stability.Induction

@[expose] public section

namespace B0182

open MeasureTheory Metric
open scoped ComplexConjugate

attribute [local instance] shiftAction measurableConstVAdd_closedBall

theorem strongInverse_of_inverse {m k : ℕ} [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hG : ∀ i (g : G i), m • g = 0)
    (hinv : ∀ ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1),
      Statements.IsSystem (ℕ →₀ ZMod m) ν → Statements.IsErgodicAction (ℕ →₀ ZMod m) ν →
        0 < Statements.ghkPow (Γ := ℕ →₀ ZMod m) ν (k + 1) evalZero →
          ∃ P : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → UnitAddCircle,
            Statements.IsPolynomial (ℕ →₀ ZMod m) ν k P ∧
              ∫ ζ, evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ) ∂ν ≠ 0) :
    Statements.StrongInverse m k G := by
  refine strongInverse_of_inverse_of_stability G hG (fun ε hε => ?_) hinv
  obtain ⟨δ, -, hδ, h⟩ := exists_isNonclassicalPoly_of_gowersAvg k hε
  refine ⟨δ, hδ, fun H _ _ _ u hu hA => ?_⟩
  obtain ⟨P, hP, hPe⟩ := h H u hu hA
  exact ⟨P, hP, hPe⟩

end B0182
