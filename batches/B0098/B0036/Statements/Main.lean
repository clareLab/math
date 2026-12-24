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

/-- R0081 Two crossing marginals defeat simultaneous smoothing whenever some qubit lies outside
  both: let Ω = (|0011⟩ + |1100⟩ + ω|0101⟩ + ω|1010⟩ + ω²|0110⟩ + ω²|1001⟩)/√6 on four qubits A, B,
  C and D, with ω = e^{2πi/3}, and let R = log 2 + (log 3)/2 − 1/1000 with natural logarithms; for
  parties a, b, c and d of a finite set of qubits and sets S and T of parties with a ∈ S ∩ T, b ∈ S
  \ T, c ∈ T \ S and d ∉ S ∪ T, let Φ be Ω on a, b, c and d, as A, B, C and D, tensored with |0⟩ on
  every other party; then for every n and every positive semidefinite operator σ of trace at most 1
  on n copies of all parties whose marginals σ_S and σ_T either both have purity at most e^{−nR} or
  both have operator norm at most e^{−nR}, the overlap ⟨Φ^{⊗n}, σ Φ^{⊗n}⟩ lies in [0,
  e^{−n/2000000}] -/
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
