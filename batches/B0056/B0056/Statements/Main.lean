module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators

noncomputable def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f (x + ∑ i, if ω i then h i else 0))‖ ^ ((2 : ℝ) ^ s)⁻¹

namespace Statements

/-- R0118 Functions on A × B with mA = 0 and B without m-torsion correlate with some u(a)·v(b) at
  least a power of their U^s norm: for natural numbers s ≥ 2 and m ≥ 1, finite abelian groups A and
  B with mA = 0 and b ↦ m·b injective on B, every f : A × B → ℂ with |f| ≤ 1 and every real number
  δ > 0 with ‖f‖_{U^s} ≥ δ, there are u : A → ℂ and v : B → ℂ with |u|, |v| ≤ 1 such that
  |E_{(a, b) ∈ A × B} f(a, b)·u(a)·v(b)| ≥ δ^C, where C = 2^s·K^(s − 2) and
  K = min(40m + 45, 240·(1 + ⌊log₂ m⌋)) -/
def TwoFactorCutNorm : Prop :=
  ∀ (s m : ℕ), 2 ≤ s → 0 < m →
    ∀ (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B],
      (∀ a : A, m • a = 0) → Function.Injective (fun b : B => m • b) →
      ∀ f : A × B → ℂ, (∀ z, ‖f z‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
        ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
          δ ^ (2 ^ s * min (40 * m + 45) (240 * (1 + Nat.log 2 m)) ^ (s - 2)) ≤
            ‖𝔼 z : A × B, f z * u z.1 * v z.2‖

/-- R0119 Functions on a product of finite abelian groups of pairwise coprime torsion correlate with
  some u_1(x_1)⋯u_n(x_n) at least a power of their U^s norm: for natural numbers n ≥ 2 and s ≥ 2,
  pairwise coprime positive integers m_1, …, m_n, finite abelian groups A_1, …, A_n with m_iA_i = 0,
  every f : A_1 × ⋯ × A_n → ℂ with |f| ≤ 1 and every real number δ > 0 with ‖f‖_{U^s} ≥ δ, there are
  u_i : A_i → ℂ with |u_i| ≤ 1 such that |E_x f(x)·u_1(x_1)⋯u_n(x_n)| ≥ δ^C, where
  C = 2^s·L^(2^s − 1), L = ∏_{i=1}^n 2^(s+1)·K_i^(s − 2) and
  K_i = min(40m_i + 45, 240·(1 + ⌊log₂ m_i⌋)) -/
def CoprimeFactorCutNorm : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → 2 ≤ s → ∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
    Pairwise (fun i j => Nat.Coprime (m i) (m j)) →
    ∀ (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)],
      (∀ i, ∀ a : A i, m i • a = 0) →
      ∀ f : (∀ i, A i) → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
        ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧
          δ ^ (2 ^ s * (∏ i, 2 ^ (s + 1) *
            min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2)) ^ (2 ^ s - 1)) ≤
            ‖𝔼 x, f x * ∏ i, u i (x i)‖

end Statements

end B0056
