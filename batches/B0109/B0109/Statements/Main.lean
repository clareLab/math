module

public import B0059.Statements.Main
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace B0109.Statements

open Matrix B0059.Statements
open scoped Kronecker ComplexOrder

def IsLocalDecomposition {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (m : ℕ) (c : Fin m → ℝ) (V : Fin m → Matrix A A ℂ)
    (W : Fin m → Matrix B B ℂ) : Prop :=
  0 < m ∧ (∀ i, V i ∈ Matrix.unitaryGroup A ℂ) ∧ (∀ i, W i ∈ Matrix.unitaryGroup B ℂ) ∧
    U = ∑ i, (c i : ℂ) • (V i ⊗ₖ W i)

def localDecompositionValue {m : ℕ} (c : Fin m → ℝ) : ℝ := 2 * (∑ i, |c i|) ^ 2 - ∑ i, c i ^ 2

noncomputable def productExtent {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (U : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x | ∃ (m : ℕ) (c : Fin m → ℝ) (V : Fin m → Matrix A A ℂ) (W : Fin m → Matrix B B ℂ),
    IsLocalDecomposition U m c V W ∧ localDecompositionValue c = x}

def IsDensityMatrix {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def IsSeparable {X Y : Type} [Fintype X] [Fintype Y] (σ : Matrix (X × Y) (X × Y) ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix X X ℂ) (τ : Fin n → Matrix Y Y ℂ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, IsDensityMatrix (ρ k)) ∧
      (∀ k, IsDensityMatrix (τ k)) ∧ σ = ∑ k, (p k : ℂ) • (ρ k ⊗ₖ τ k)

noncomputable def robustness {X Y : Type} [Fintype X] [Fintype Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  sInf {s | 0 ≤ s ∧ ∃ σ, IsSeparable σ ∧
    IsSeparable (((1 + s : ℝ) : ℂ)⁻¹ • (ρ + (s : ℂ) • σ))}

noncomputable def choiState {A B : Type} [Fintype A] [Fintype B]
    (U : Matrix (A × B) (A × B) ℂ) : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ :=
  fun x y => ((Fintype.card A * Fintype.card B : ℕ) : ℂ)⁻¹ * U (x.1.2, x.2.2) (x.1.1, x.2.1) *
    star (U (y.1.2, y.2.2) (y.1.1, y.2.1))

noncomputable def choiRobustness {A B : Type} [Fintype A] [Fintype B]
    (U : Matrix (A × B) (A × B) ℂ) : ℝ :=
  1 + 2 * robustness (choiState U)

noncomputable def loStarCost {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (G : Op (A × B)) : ℝ :=
  sInf {x | ∃ (m : ℕ) (c : Fin m → ℝ) (F : Fin m → Op (A × B)), (∀ t, IsLOStar (F t)) ∧
    (∀ X, G X = ∑ t, (c t : ℂ) • F t X) ∧ ∑ t, |c t| = x}

/-- R0253 Product extent exceeds Choi–Jamiołkowski robustness for an eight-qubit diagonal unitary:
  with γ as in R0163 and LO⋆ as in R0124, the unitary U of R0125 has Choi–Jamiołkowski robustness
  R_c(U) = 7, every expression U = Σ_{i<m} c_i V_i ⊗ W_i with m ≥ 1, real c_i and unitaries V_i on
  A and W_i on B has 2(Σ_i |c_i|)² − Σ_i c_i² ≥ 7 + 2^(−16), conjugation 𝒰 by U has
  γ_LO⋆(𝒰) ≥ 7 + 2^(−16), and the product extent ξ(U) has ξ(U) ≥ γ_LO⋆(𝒰) and
  ξ(U) ≥ R_c(U) + 2^(−16) -/
def ProductExtentChoiRobustnessGap : Prop :=
  choiRobustness controlledPhase = 7 ∧
  (∀ (m : ℕ) (c : Fin m → ℝ) (V : Fin m → Matrix (Fin 4) (Fin 4) ℂ)
      (W : Fin m → Matrix Target Target ℂ),
      IsLocalDecomposition controlledPhase m c V W → 7 + 1 / 65536 ≤ localDecompositionValue c) ∧
  7 + 1 / 65536 ≤ loStarCost (fun X => controlledPhase * X * controlledPhaseᴴ) ∧
  loStarCost (fun X => controlledPhase * X * controlledPhaseᴴ) ≤ productExtent controlledPhase ∧
  choiRobustness controlledPhase + 1 / 65536 ≤ productExtent controlledPhase

end B0109.Statements
