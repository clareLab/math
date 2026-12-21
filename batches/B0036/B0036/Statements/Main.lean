module

public import B0031.Statements.Main
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace B0036.Statements

open Matrix B0031.Statements
open scoped ComplexOrder

abbrev Config (κ : Type) : Type := κ → Fin 2

noncomputable def embedded {κ : Type} [Fintype κ] [DecidableEq κ] (a b c d : κ)
    (x : Config κ) : ℂ :=
  if ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → x i = 0 then state (x a, x b, x c, x d) else 0

noncomputable def embeddedPow {κ : Type} [Fintype κ] [DecidableEq κ] (a b c d : κ) (n : ℕ)
    (x : Fin n → Config κ) : ℂ :=
  ∏ i, embedded a b c d (x i)

def glue {κ : Type} [DecidableEq κ] (S : Finset κ) (u : {i // i ∈ S} → Fin 2)
    (v : {i // i ∉ S} → Fin 2) : Config κ :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩

def marginalOn {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) :
    Matrix (Fin n → {i // i ∈ S} → Fin 2) (Fin n → {i // i ∈ S} → Fin 2) ℂ :=
  fun u u' => ∑ v : Fin n → {i // i ∉ S} → Fin 2,
    σ (fun k => glue S (u k) (v k)) (fun k => glue S (u' k) (v k))

/-- R0081 Two crossing marginals defeat simultaneous smoothing for every pair of crossing sets of
  qubits that leaves some qubit outside both: write ω = (−1 + i√3)/2 and let Ω be the unit vector on
  four qubits A, B, C and D whose entries, indexed by the words x = x_A x_B x_C x_D in {0, 1}^4, are
  Ω(0011) = Ω(1100) = 1/√6, Ω(0101) = Ω(1010) = ω/√6, Ω(0110) = Ω(1001) = ω²/√6 and 0 at the other
  ten words; let the parties form a finite set, each party holding one qubit, so that the basis of
  all parties is indexed by the configurations, the maps from the parties to {0, 1}; let a, b, c and
  d be parties and S and T sets of parties such that a lies in S and in T, b lies in S but not in T,
  c lies in T but not in S, and d lies in neither; let Φ be the vector on all parties in which a, b,
  c and d carry Ω as A, B, C and D and every other party carries the basis vector 0, that is, Φ(x) =
  Ω(x(a) x(b) x(c) x(d)) if x is 0 at every party other than a, b, c and d, and Φ(x) = 0 otherwise;
  for a natural number n, the n copies of all parties, with the copies of each party merged into one
  party, have the basis indexed by the maps x from {0, …, n−1} to the configurations, and Φ^{⊗n}(x)
  is the product over i < n of Φ(x_i); for a complex matrix σ indexed by these maps and a set U of
  parties, its marginal σ_U is the matrix indexed by the maps u from {0, …, n−1} to the maps from U
  to {0, 1} whose entry at (u, u′) is the sum, over all maps v from {0, …, n−1} to the maps from the
  parties outside U to {0, 1}, of σ(x, x′), where x_i and x′_i are the configurations that agree
  with u_i and u′_i on U and with v_i outside U; let R = log 2 + (log 3)/2 − 1/1000 with natural
  logarithms, where log 2 + (log 3)/2 is the von Neumann entropy of the marginals of Φ on S and on
  T; then for every n and every positive semidefinite σ of trace at most 1 such that either Tr(σ_S²)
  ≤ e^{−nR} and Tr(σ_T²) ≤ e^{−nR}, or both e^{−nR} I − σ_S and e^{−nR} I − σ_T are positive
  semidefinite, the overlap ⟨Φ^{⊗n}, σ Φ^{⊗n}⟩, the sum over all x and y of the complex conjugate of
  Φ^{⊗n}(x) times σ(x, y) Φ^{⊗n}(y), is a real number in the closed interval [0, e^{−n/2000000}] -/
def CrossingMarginals : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (a b c d : κ) (S T : Finset κ),
    a ∈ S → a ∈ T → b ∈ S → b ∉ T → c ∈ T → c ∉ S → d ∉ S → d ∉ T →
    ∀ (n : ℕ) (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ), σ.PosSemidef →
      σ.trace.re ≤ 1 →
      (((marginalOn S σ * marginalOn S σ).trace.re ≤ Real.exp (-(n * rate)) ∧
          (marginalOn T σ * marginalOn T σ).trace.re ≤ Real.exp (-(n * rate))) ∨
        ((Real.exp (-(n * rate)) •
            (1 : Matrix (Fin n → {i // i ∈ S} → Fin 2) (Fin n → {i // i ∈ S} → Fin 2) ℂ) -
            marginalOn S σ).PosSemidef ∧
          (Real.exp (-(n * rate)) •
            (1 : Matrix (Fin n → {i // i ∈ T} → Fin 2) (Fin n → {i // i ∈ T} → Fin 2) ℂ) -
            marginalOn T σ).PosSemidef)) →
      (star (embeddedPow a b c d n) ⬝ᵥ (σ *ᵥ embeddedPow a b c d n)).im = 0 ∧
        0 ≤ (star (embeddedPow a b c d n) ⬝ᵥ (σ *ᵥ embeddedPow a b c d n)).re ∧
        (star (embeddedPow a b c d n) ⬝ᵥ (σ *ᵥ embeddedPow a b c d n)).re ≤
          Real.exp (-(n : ℝ) / 2000000)

end B0036.Statements
