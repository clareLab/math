module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0059.Statements

open Matrix
open scoped Kronecker

abbrev Op (ι : Type) : Type := Matrix ι ι ℂ → Matrix ι ι ℂ

def IsLOStar {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : Op (A × B)) : Prop :=
  ∃ (r s : ℕ) (K : ℕ → Fin r → Matrix A A ℂ) (L : ℕ → Fin s → Matrix B B ℂ) (a : ℕ → ℕ → ℝ),
    HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1 ∧
    HasSum (fun j => ∑ m, (L j m)ᴴ * L j m) 1 ∧
    (∀ i j, |a i j| ≤ 1) ∧
    ∀ X, HasSum (fun p : ℕ × ℕ => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) (G X)

inductive IsLOCC {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Op (α × β) → Prop
  | product (r s : ℕ) (K : Fin r → Matrix α α ℂ) (L : Fin s → Matrix β β ℂ) :
      ∑ l, (K l)ᴴ * K l = 1 → ∑ m, (L m)ᴴ * L m = 1 →
      IsLOCC fun X => ∑ l, ∑ m, (K l ⊗ₖ L m) * X * (K l ⊗ₖ L m)ᴴ
  | alice (n r : ℕ) (K : Fin n → Fin r → Matrix α α ℂ) (Λ : Fin n → Op (α × β)) :
      ∑ i, ∑ l, (K i l)ᴴ * K i l = 1 → (∀ i, IsLOCC (Λ i)) →
      IsLOCC fun X => ∑ i, Λ i (∑ l, (K i l ⊗ₖ (1 : Matrix β β ℂ)) * X *
        (K i l ⊗ₖ (1 : Matrix β β ℂ))ᴴ)
  | bob (n r : ℕ) (L : Fin n → Fin r → Matrix β β ℂ) (Λ : Fin n → Op (α × β)) :
      ∑ i, ∑ l, (L i l)ᴴ * L i l = 1 → (∀ i, IsLOCC (Λ i)) →
      IsLOCC fun X => ∑ i, Λ i (∑ l, ((1 : Matrix α α ℂ) ⊗ₖ L i l) * X *
        ((1 : Matrix α α ℂ) ⊗ₖ L i l)ᴴ)

def embedAnc {A B A' B' : Type} (X : Matrix (A × B) (A × B) ℂ) (a : A' → ℂ) (b : B' → ℂ) :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  fun p q => X (p.1.1, p.2.1) (q.1.1, q.2.1) * (a p.1.2 * star (a q.1.2)) *
    (b p.2.2 * star (b q.2.2))

def traceAnc {A B A' B' : Type} [Fintype A'] [Fintype B']
    (Y : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun p q => ∑ i, ∑ j, Y ((p.1, i), (p.2, j)) ((q.1, i), (q.2, j))

def IsLOCCChannel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : Op (A × B)) : Prop :=
  ∃ (p q : ℕ) (Λ : Op ((A × Fin p) × (B × Fin q))) (a : Fin p → ℂ) (b : Fin q → ℂ),
    IsLOCC Λ ∧ ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      ∀ X, G X = traceAnc (Λ (embedAnc X a b))

def IsSEPStar {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : Op (A × B)) : Prop :=
  ∃ (r : ℕ) (P : ℕ → Fin r → Matrix A A ℂ) (Q : ℕ → Fin r → Matrix B B ℂ) (s : ℕ → ℝ),
    (∀ i, |s i| ≤ 1) ∧
    HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1 ∧
    ∀ X, HasSum (fun i => (s i : ℂ) • ∑ l, (P i l ⊗ₖ Q i l) * X * (P i l ⊗ₖ Q i l)ᴴ) (G X)

abbrev TensorIndex (d k : ℕ) : Type := Fin k → Fin (d + 1)

def zeroSwap (d : ℕ) (p : Fin (d + 1) × Fin (d + 1)) : Fin (d + 1) × Fin (d + 1) :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then p else (p.2, p.1)

def zeroSwapPower (d k : ℕ) :
    Matrix (TensorIndex d k × TensorIndex d k) (TensorIndex d k × TensorIndex d k) ℂ :=
  fun p q => ∏ c, if (p.1 c, p.2 c) = zeroSwap d (q.1 c, q.2 c) then 1 else 0

abbrev Target : Type := Fin 3 → Fin 4

def phase (w : Target) (j : Fin 4) : ℂ :=
  Complex.I ^ ((Fin.cons (0 : Fin 4) w : Fin 4 → Fin 4) j : ℕ)

def controlledPhase : Matrix (Fin 4 × Target) (Fin 4 × Target) ℂ :=
  Matrix.diagonal fun p => phase p.2 p.1

/-- R0124 Classical communication can lower the quasiprobability cost of cutting a two-party unitary
  by an unbounded factor: for integers d ≥ 1 and k ≥ 1, let P_d be the unitary on ℂ^(d+1) ⊗ ℂ^(d+1)
  that exchanges e_0 ⊗ e_i and e_i ⊗ e_0 for 1 ≤ i ≤ d and fixes the other standard basis vectors,
  and let 𝒰 be conjugation by P_d^⊗k on A ⊗ B, with A and B the k-th tensor powers of the first and
  of the second factor; then every decomposition 𝒰 = Σ_t c_t G_t into finitely many maps G_t in LO⋆
  with real c_t has Σ_t |c_t| ≥ d^(2k), and some decomposition 𝒰 = Σ_t c_t Λ_t into finitely many
  LOCC channels Λ_t of finitely many rounds, each with finitely many outcomes, with real c_t has Σ_t
  |c_t| = 2(4d)^k − 1, where LO⋆ consists of the maps X ↦ Σ_{i,j∈ℕ} a_ij Σ_{l=1}^r Σ_{m=1}^s (K_il ⊗
  L_jm)X(K_il ⊗ L_jm)† for real a_ij with |a_ij| ≤ 1 and linear maps K_il on A and L_jm on B with
  Σ_i Σ_l K_il†K_il = 1 and Σ_j Σ_m L_jm†L_jm = 1 -/

def ZeroSwapCosts : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
    (∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (TensorIndex d k × TensorIndex d k)),
        (∀ t, IsLOStar (G t)) →
        (∀ X, zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ = ∑ t, (c t : ℂ) • G t X) →
        (d : ℝ) ^ (2 * k) ≤ ∑ t, |c t|) ∧
    (∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (TensorIndex d k × TensorIndex d k)),
        (∀ t, IsLOCCChannel (Λ t)) ∧
        (∀ X, zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
        ∑ t, |c t| = 2 * (4 * (d : ℝ)) ^ k - 1)

/-- R0125 Classical communication strictly lowers the quasiprobability cost of cutting an
  eight-qubit diagonal unitary, to exactly 7: with SEP⋆ as in R0163 and LO⋆ as in R0124, let A = ℂ^4
  with standard basis e_1, …, e_4, let B have the orthonormal basis f_z indexed by the 64 vectors z
  = (1, z_2, z_3, z_4) with z_2, z_3, z_4 ∈ {1, i, −1, −i}, and let 𝒰 be conjugation by the unitary
  U on A ⊗ B with U(e_j ⊗ f_z) = z_j e_j ⊗ f_z; then every LOCC channel on A ⊗ B of finitely many
  rounds, each with finitely many outcomes, lies in SEP⋆, some decomposition 𝒰 = Σ_t c_t Λ_t into
  finitely many such LOCC channels Λ_t with real c_t has Σ_t |c_t| = 7, every decomposition 𝒰 = Σ_t
  c_t G_t into finitely many maps G_t in SEP⋆ with real c_t has Σ_t |c_t| ≥ 7, and every such
  decomposition into maps G_t in LO⋆ has Σ_t |c_t| ≥ 7 + 2^(−16) -/

def ControlledPhaseCosts : Prop :=
  (∀ G : Op (Fin 4 × Target), IsLOCCChannel G → IsSEPStar G) ∧
  (∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (Fin 4 × Target)),
      (∀ t, IsLOCCChannel (Λ t)) ∧
      (∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
      ∑ t, |c t| = 7) ∧
  (∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 4 × Target)),
      (∀ t, IsSEPStar (G t)) →
      (∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • G t X) →
      7 ≤ ∑ t, |c t|) ∧
  (∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 4 × Target)),
      (∀ t, IsLOStar (G t)) →
      (∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • G t X) →
      7 + 1 / 65536 ≤ ∑ t, |c t|)

end B0059.Statements
