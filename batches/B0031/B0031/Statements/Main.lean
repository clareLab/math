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

/-- R0072 Two crossing marginals defeat simultaneous smoothing: write ω = (−1 + i√3)/2 and let Ω
  be the unit vector on four qubits A, B, C and D whose entries, indexed by the words x = x_A x_B
  x_C x_D in {0, 1}^4, are Ω(0011) = Ω(1100) = 1/√6, Ω(0101) = Ω(1010) = ω/√6, Ω(0110) = Ω(1001) =
  ω²/√6 and 0 at the other ten words; each p in {0, 1}^2 is written as the two-bit word p(0) p(1);
  for a natural number n, the n copies of the four qubits, with the copies of each qubit merged
  into one party, have the basis indexed by the maps x from {0, …, n−1} to {0, 1}^4, and Ω^{⊗n}(x)
  is the product over i < n of Ω(x_i); for a complex matrix σ indexed by these maps, its AB
  marginal σ_AB and its AC marginal σ_AC are the matrices indexed by the maps a from
  {0, …, n−1} to {0, 1}^2 whose entry at (a, a′) is the sum, over all maps c from
  {0, …, n−1} to {0, 1}^2, of σ(x, x′), where x_i is the word a_i(0) a_i(1) c_i(0) c_i(1) and
  x′_i is a′_i(0) a′_i(1) c_i(0) c_i(1) for σ_AB, and x_i is a_i(0) c_i(0) a_i(1) c_i(1) and x′_i
  is a′_i(0) c_i(0) a′_i(1) c_i(1) for σ_AC; let R = log 2 + (log 3)/2 − 1/1000 with natural
  logarithms, where log 2 + (log 3)/2 is the von Neumann entropy of the AB marginal of Ω and of
  its AC marginal; then for every n and every positive semidefinite σ of trace at most 1 such that
  either Tr(σ_AB²) ≤ e^{−nR} and Tr(σ_AC²) ≤ e^{−nR}, or both e^{−nR} I − σ_AB and e^{−nR} I − σ_AC
  are positive semidefinite, the overlap ⟨Ω^{⊗n}, σ Ω^{⊗n}⟩, the sum over all x and y of the
  complex conjugate of Ω^{⊗n}(x) times σ(x, y) Ω^{⊗n}(y), is a real number in the closed
  interval [0, e^{−n/2000000}] -/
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
