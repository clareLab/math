module

public import B0031.Statements.Main

@[expose] public section

namespace B0048.Statements

open Matrix B0031.Statements
open scoped ComplexOrder

def tensorOne {n : ℕ} (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  fun a a' => if ∀ i, (a i).2 = (a' i).2 then τ (fun i => (a i).1) (fun i => (a' i).1) else 0

noncomputable def conditionalRate : ℝ := Real.log 3 / 2 - 1 / 1000

/-- R0106 Two conditional min-entropy bounds with a common conditioning system defeat simultaneous
  smoothing: with Ω on four qubits A, B, C and D as in R0072, let R′ = (log 3)/2 − 1/1000 with
  natural logarithms; then for every n, every subnormalized state σ on n copies of the four qubits,
  with marginals σ_AB on A^nB^n and σ_AC on A^nC^n, and all subnormalized states τ and τ′ on A^n
  such that σ_AB ≤ e^{−nR′} τ ⊗ 1_{B^n} and σ_AC ≤ e^{−nR′} τ′ ⊗ 1_{C^n}, the overlap ⟨Ω^{⊗n}, σ
  Ω^{⊗n}⟩ lies in [0, e^{−n/2000000}] -/
def NoConditionalSmoothing : Prop :=
  ∀ (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ)
    (τ τ' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
    σ.PosSemidef → σ.trace.re ≤ 1 → τ.PosSemidef → τ.trace.re ≤ 1 → τ'.PosSemidef →
    τ'.trace.re ≤ 1 →
    (Real.exp (-(n * conditionalRate)) • tensorOne τ - marginal cutAB σ).PosSemidef →
    (Real.exp (-(n * conditionalRate)) • tensorOne τ' - marginal cutAC σ).PosSemidef →
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000)

end B0048.Statements
