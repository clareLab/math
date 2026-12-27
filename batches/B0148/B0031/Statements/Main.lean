module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace B0031.Statements

open Matrix
open scoped ComplexOrder

abbrev Word : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

abbrev Pair : Type := Fin 2 × Fin 2

def cutAB (a c : Pair) : Word := (a.1, a.2, c.1, c.2)

def cutAC (a c : Pair) : Word := (a.1, c.1, a.2, c.2)

def marginal (e : Pair → Pair → Word) {n : ℕ} (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  fun a a' => ∑ c : Fin n → Pair, σ (fun i => e (a i) (c i)) (fun i => e (a' i) (c i))

noncomputable def cubeRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

noncomputable def state (x : Word) : ℂ :=
  if x = (0, 0, 1, 1) ∨ x = (1, 1, 0, 0) then 1 / Real.sqrt 6
  else if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) then cubeRoot / Real.sqrt 6
  else if x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then cubeRoot ^ 2 / Real.sqrt 6
  else 0

noncomputable def statePow (n : ℕ) (x : Fin n → Word) : ℂ := ∏ i, state (x i)

noncomputable def rate : ℝ := Real.log 2 + Real.log 3 / 2 - 1 / 1000

/-- R0072 Two crossing marginals defeat simultaneous smoothing: let Ω = (|0011⟩ + |1100⟩ + ω|0101⟩ +
  ω|1010⟩ + ω²|0110⟩ + ω²|1001⟩)/√6 on four qubits A, B, C and D, with ω = e^{2πi/3}, and let R =
  log 2 + (log 3)/2 − 1/1000 with natural logarithms; then for every n and every positive
  semidefinite operator σ of trace at most 1 on n copies of the four qubits whose marginals σ_AB on
  A^nB^n and σ_AC on A^nC^n either both have purity at most e^{−nR} or both have operator norm at
  most e^{−nR}, the overlap ⟨Ω^{⊗n}, σ Ω^{⊗n}⟩ lies in [0, e^{−n/2000000}] -/
def NoSimultaneousSmoothing : Prop :=
  ∀ (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ), σ.PosSemidef → σ.trace.re ≤ 1 →
    (((marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)) ∧
        (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate))) ∨
      ((Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
          marginal cutAB σ).PosSemidef ∧
        (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
          marginal cutAC σ).PosSemidef)) →
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000)

end B0031.Statements
