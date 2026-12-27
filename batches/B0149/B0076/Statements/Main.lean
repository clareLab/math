module

public import B0059.Statements.Main
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace B0076.Statements

open Matrix
open B0059.Statements (Op IsLOStar IsLOCCChannel TensorIndex zeroSwapPower)
open scoped Kronecker ENNReal

abbrev Map (ι κ : Type) : Type := Matrix ι ι ℂ → Matrix κ κ ℂ

def IsSignedLO {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] (G : Map (A × B) (A' × B')) : Prop :=
  ∃ (r₁ r₂ s₁ s₂ : ℕ) (P : Fin r₁ → Matrix A' A ℂ) (Q : Fin r₂ → Matrix A' A ℂ)
    (R : Fin s₁ → Matrix B' B ℂ) (S : Fin s₂ → Matrix B' B ℂ),
    ∑ l, (P l)ᴴ * P l + ∑ l, (Q l)ᴴ * Q l = 1 ∧
    ∑ k, (R k)ᴴ * R k + ∑ k, (S k)ᴴ * S k = 1 ∧
    ∀ X, G X = ∑ l, ∑ k, (P l ⊗ₖ R k) * X * (P l ⊗ₖ R k)ᴴ
      - ∑ l, ∑ k, (P l ⊗ₖ S k) * X * (P l ⊗ₖ S k)ᴴ
      - ∑ l, ∑ k, (Q l ⊗ₖ R k) * X * (Q l ⊗ₖ R k)ᴴ
      + ∑ l, ∑ k, (Q l ⊗ₖ S k) * X * (Q l ⊗ₖ S k)ᴴ

def IsSEPStar {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [Fintype B'] (G : Map (A × B) (A' × B')) : Prop :=
  ∃ (r : ℕ) (P : ℕ → Fin r → Matrix A' A ℂ) (Q : ℕ → Fin r → Matrix B' B ℂ) (s : ℕ → ℝ),
    (∀ i, |s i| ≤ 1) ∧
    HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1 ∧
    ∀ X, HasSum (fun i => (s i : ℂ) • ∑ l, (P i l ⊗ₖ Q i l) * X * (P i l ⊗ₖ Q i l)ᴴ) (G X)

noncomputable def cost {ι κ : Type} (S : Map ι κ → Prop) (N : Map ι κ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Map ι κ)
    (_ : (∀ t, S (G t)) ∧ ∀ X, N X = ∑ t, (c t : ℂ) • G t X), ENNReal.ofReal (∑ t, |c t|)

def swapWithBasisZeroChannel (d : ℕ) : Op (TensorIndex d 1 × TensorIndex d 1) :=
  fun X => zeroSwapPower d 1 * X * (zeroSwapPower d 1)ᴴ

/-- R0163 Cutting a bipartite operation by signed local operations costs at most the product of the
  input dimensions times its SEP⋆ cost: for complex spaces A, B, A′ and B′ of finite dimension with
  a = dim A ≥ 1 and b = dim B ≥ 1, every map 𝒩 from matrices on A ⊗ B to matrices on A′ ⊗ B′ has
  γ_LO±(𝒩) ≤ ab·γ_SEP⋆(𝒩), where γ_S(𝒩) is the infimum in [0, ∞] of Σ_t |c_t| over the
  decompositions 𝒩 = Σ_t c_t G_t into finitely many maps G_t in S with real c_t, and LO± consists of
  the maps (𝒫 − 𝒬) ⊗ (ℛ − 𝒮) for completely positive maps 𝒫, 𝒬 from matrices on A to matrices on A′
  and ℛ, 𝒮 from matrices on B to matrices on B′ with 𝒫 + 𝒬 and ℛ + 𝒮 trace preserving, and SEP⋆
  consists of the maps X ↦ Σ_{i∈ℕ} s_i Σ_{l=1}^r (P_il ⊗ Q_il)X(P_il ⊗ Q_il)† for real s_i with
  |s_i| ≤ 1 and linear maps P_il: A → A′ and Q_il: B → B′ with Σ_i Σ_l P_il†P_il ⊗ Q_il†Q_il = 1 -/
def ProductCostElementary : Prop :=
  ∀ (A B A' B' : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype A'] [Fintype B'] (N : Map (A × B) (A' × B')),
    cost IsSignedLO N ≤
      (Fintype.card A * Fintype.card B : ℝ≥0∞) * cost IsSEPStar N

/-- R0164 Cutting a bipartite operation by signed local operations costs at most 16 times the sum of
  the input dimensions times its SEP⋆ cost: with γ, LO± and SEP⋆ as in R0163, for complex spaces A,
  B, A′ and B′ of finite dimension with a = dim A ≥ 1 and b = dim B ≥ 1, every map 𝒩 from matrices
  on A ⊗ B to matrices on A′ ⊗ B′ has γ_LO±(𝒩) ≤ 16(a + b)·γ_SEP⋆(𝒩) -/
def ProductCostBound : Prop :=
  ∀ (A B A' B' : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype A'] [Fintype B'] (N : Map (A × B) (A' × B')),
    cost IsSignedLO N ≤
      16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) * cost IsSEPStar N

/-- R0165 The advantage of classical communication in cutting a bipartite operation is of the order
  of the local dimension: with γ as in R0163 and LO⋆ as in R0124, for complex spaces A and B of
  finite dimensions a ≥ 1 and b ≥ 1, every map 𝒩 on matrices on A ⊗ B has γ_LO⋆(𝒩) ≤ 16(a +
  b)·γ_LOCC(𝒩), where LOCC consists of the LOCC channels of finitely many rounds, each with finitely
  many outcomes; and for every integer d ≥ 1, conjugation 𝒫_d by P_d on ℂ^(d+1) ⊗ ℂ^(d+1) that
  exchanges e_0 ⊗ e_i and e_i ⊗ e_0 for 1 ≤ i ≤ d and fixes the other standard basis vectors has
  γ_LOCC(𝒫_d) ≤ 8d − 1 and d² ≤ γ_LO⋆(𝒫_d) -/
def LocalCostRatio : Prop :=
  (∀ (A B : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
      [Nonempty B] (N : Op (A × B)),
      cost IsLOStar N ≤ 16 * ((Fintype.card A : ℝ≥0∞) + Fintype.card B) *
        cost IsLOCCChannel N) ∧
  ∀ d : ℕ, 1 ≤ d →
    cost IsLOCCChannel (swapWithBasisZeroChannel d) ≤ ENNReal.ofReal (8 * (d : ℝ) - 1) ∧
    (d : ℝ≥0∞) ^ 2 ≤ cost IsLOStar (swapWithBasisZeroChannel d)

end B0076.Statements
