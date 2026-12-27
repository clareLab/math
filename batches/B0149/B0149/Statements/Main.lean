module

public import B0059.Statements.Main
public import B0076.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0149.Statements

open Matrix B0059.Statements
open scoped Kronecker

def controlledUnitary {J B : Type} [DecidableEq J] (V : J → Matrix B B ℂ) :
    Matrix (J × B) (J × B) ℂ :=
  fun p q => if p.1 = q.1 then V q.1 p.2 q.2 else 0

noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

def shiftX : Matrix (Fin 3) (Fin 3) ℂ := fun a b => if a = b + 1 then 1 else 0

noncomputable def phaseZ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun a => omega ^ (a : ℕ)

noncomputable def qutritTargets : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![1, shiftX, phaseZ]

/-- R0363 Cutting a controlled unitary with n targets costs at most 2n − 1 with classical
  communication and, when the targets are mutually orthogonal, exactly 2n − 1 also with signed
  separable operations, extending the LOCC upper bound and the SEP⋆ lower bound in R0125: with SEP⋆
  as in R0163, for finite nonempty sets J and B with n = |J| and unitaries V_j on ℂ^B, j ∈ J, let 𝒰
  be conjugation by U = Σ_j e_j e_j† ⊗ V_j on ℂ^J ⊗ ℂ^B; then some decomposition 𝒰 = Σ_t c_t Λ_t
  into finitely many finite-round, finite-outcome LOCC channels Λ_t with real c_t has
  Σ_t |c_t| = 2n − 1, and if tr(V_j†V_k) = 0 for j ≠ k, every decomposition 𝒰 = Σ_t c_t G_t into
  finitely many maps G_t in SEP⋆ with real c_t has Σ_t |c_t| ≥ 2n − 1 -/
def ControlledUnitaryCosts : Prop :=
  ∀ (J B : Type) [Fintype J] [DecidableEq J] [Nonempty J] [Fintype B] [DecidableEq B]
    [Nonempty B] (V : J → Matrix B B ℂ), (∀ j, (V j)ᴴ * V j = 1) →
    (∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (J × B)),
        (∀ t, IsLOCCChannel (Λ t)) ∧
        (∀ X, controlledUnitary V * X * (controlledUnitary V)ᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
        ∑ t, |c t| = 2 * (Fintype.card J : ℝ) - 1) ∧
    ((∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0) →
      ∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (J × B)),
        (∀ t, IsSEPStar (G t)) →
        (∀ X, controlledUnitary V * X * (controlledUnitary V)ᴴ = ∑ t, (c t : ℂ) • G t X) →
        2 * (Fintype.card J : ℝ) - 1 ≤ ∑ t, |c t|)

/-- R0364 Classical communication lowers the quasiprobability cost of cutting a two-qutrit
  controlled unitary to 5, in smaller local dimensions than in the separations proved in R0125 and
  R0165: with γ and SEP⋆ as in R0163 and LO⋆ as in R0124, let ω = e^(2πi/3), let X and Z be the
  matrices on ℂ^3 with X e_j = e_(j+1) and Z e_j = ω^j e_j for j ∈ ℤ/3, and let 𝒰 be conjugation by
  U = e_0e_0† ⊗ 1 + e_1e_1† ⊗ X + e_2e_2† ⊗ Z on ℂ^3 ⊗ ℂ^3; then some decomposition 𝒰 = Σ_t c_t Λ_t
  into finitely many finite-round, finite-outcome LOCC channels Λ_t with real c_t has Σ_t |c_t| = 5,
  every decomposition 𝒰 = Σ_t c_t G_t into finitely many maps G_t in SEP⋆ with real c_t has
  Σ_t |c_t| ≥ 5, every such decomposition into maps G_t in LO⋆ has Σ_t |c_t| ≥
  5 + 67971/1924146069017, and γ_LO⋆(𝒰) ≤ 45 -/
def QutritControlledCosts : Prop :=
  (∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (Fin 3 × Fin 3)),
      (∀ t, IsLOCCChannel (Λ t)) ∧
      (∀ X, controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ =
        ∑ t, (c t : ℂ) • Λ t X) ∧
      ∑ t, |c t| = 5) ∧
  (∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 3 × Fin 3)),
      (∀ t, IsSEPStar (G t)) →
      (∀ X, controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ =
        ∑ t, (c t : ℂ) • G t X) →
      5 ≤ ∑ t, |c t|) ∧
  (∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 3 × Fin 3)),
      (∀ t, IsLOStar (G t)) →
      (∀ X, controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ =
        ∑ t, (c t : ℂ) • G t X) →
      5 + 67971 / 1924146069017 ≤ ∑ t, |c t|) ∧
  B0076.Statements.cost IsLOStar
      (fun X => controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ) ≤ 45

end B0149.Statements
