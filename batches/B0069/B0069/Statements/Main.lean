module

public import B0056.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace B0069

open Finset
open scoped BigOperators

def IsPolynomialOfDegreeAtMost {X : Type*} [AddCommGroup X] (d : ℕ) (P : X → UnitAddCircle) :
    Prop :=
  ∀ (x : X) (h : Fin (d + 1) → X),
    ∑ ω : Fin (d + 1) → Bool, (-1 : ℤ) ^ #{i | ω i} • P (x + ∑ i, if ω i then h i else 0) = 0

namespace Statements

/-- R0146 Polynomial inverse theorems for the U^s norm on finite abelian groups of pairwise coprime
  torsion give one on their product: for natural numbers s ≥ 2 and n, pairwise coprime positive
  integers m_1, …, m_n, finite abelian groups A_1, …, A_n with m_iA_i = 0 and real numbers c and
  D_1, …, D_n with 0 < c ≤ 1 and D_i ≥ 1 such that for every i, every g : A_i → ℂ with |g| ≤ 1
  and every real number η > 0 with ‖g‖_{U^s} ≥ η there is a non-classical polynomial P : A_i → ℝ/ℤ
  of degree at most s − 1 with |E_{a ∈ A_i} g(a)·e(−P(a))| ≥ c·η^(D_i),
  every f : A_1 × ⋯ × A_n → ℂ with |f| ≤ 1 and every real number δ > 0 with ‖f‖_{U^s} ≥ δ, there
  are non-classical polynomials Q_i : A_i → ℝ/ℤ of degree at most s − 1 such that
  Q(x) = Q_1(x_1) + ⋯ + Q_n(x_n) is a non-classical polynomial of degree at most s − 1 and
  |E_x f(x)·e(−Q(x))| ≥ (c·δ^(2^s))^((M + 1)^(2^s − 1)), where e(t) = exp(2πit),
  M = L·∏_{i=1}^n 2D_i, L = ∏_{i=1}^n 2^(s+1)·K_i^(s − 2) and
  K_i = min(40m_i + 45, 240·(1 + ⌊log₂ m_i⌋)) -/
def CoprimeFactorInverseTheorem : Prop :=
  ∀ (n s : ℕ), 2 ≤ s → ∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
    Pairwise (fun i j => Nat.Coprime (m i) (m j)) →
    ∀ (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)],
      (∀ i, ∀ a : A i, m i • a = 0) →
      ∀ (c : ℝ) (D : Fin n → ℝ), 0 < c → c ≤ 1 → (∀ i, 1 ≤ D i) →
      (∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ B0056.gowersNorm s g →
        ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
          c * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖) →
      ∀ f : (∀ i, A i) → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ B0056.gowersNorm s f →
        ∃ Q : ∀ i, A i → UnitAddCircle, (∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i)) ∧
          IsPolynomialOfDegreeAtMost (s - 1) (fun x : ∀ i, A i => ∑ i, Q i (x i)) ∧
          (c * δ ^ 2 ^ s) ^ ((((∏ i, 2 ^ (s + 1) *
              min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2) : ℕ) : ℝ) *
                ∏ i, 2 * D i + 1) ^ (2 ^ s - 1 : ℕ)) ≤
            ‖𝔼 x, f x * (AddCircle.toCircle (-∑ i, Q i (x i)) : ℂ)‖

/-- R0147 Some unimodular function on ℤ/m × ℤ/(m + 1) has U^s norm at least 1/2 for every s ≥ 3
  but correlation at most √(2/(m + 1)) with every u(a)·v(b): for every positive integer m, the
  function f : ℤ/m × ℤ/(m + 1) → ℂ with f(a, b) = exp(2πi·ι(a)·ι(b)/m), where ι(x) is the least
  non-negative representative of x, has |f| = 1, satisfies
  |E_{(a, b) ∈ ℤ/m × ℤ/(m + 1)} f(a, b)·u(a)·v(b)| ≤ √(2/(m + 1)) for all u : ℤ/m → ℂ and
  v : ℤ/(m + 1) → ℂ with |u|, |v| ≤ 1, and has ‖f‖_{U^s} ≥ 1/2 for every natural number s ≥ 3 -/
def ZModProductPhase : Prop :=
  ∀ (m : ℕ) [NeZero m] (f : ZMod m × ZMod (m + 1) → ℂ),
    (∀ z, f z = Complex.exp (2 * Real.pi * Complex.I * ((z.1.val * z.2.val : ℕ) : ℂ) / m)) →
      (∀ z, ‖f z‖ = 1) ∧
      (∀ (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ), (∀ a, ‖u a‖ ≤ 1) → (∀ b, ‖v b‖ ≤ 1) →
        ‖𝔼 z, f z * u z.1 * v z.2‖ ≤ Real.sqrt (2 / (m + 1))) ∧
      ∀ s : ℕ, 3 ≤ s → 1 / 2 ≤ B0056.gowersNorm s f

/-- R0148 On ℤ/m × ℤ/(m + 1), power bounds δ^C for correlation with some u(a)·v(b) in terms of the
  U^s norm δ, s ≥ 3, need C ≥ (1/2)·log₂((m + 1)/2): for every positive integer m, every natural
  number s ≥ 3 and every real number C such that every f : ℤ/m × ℤ/(m + 1) → ℂ with |f| ≤ 1 and
  ‖f‖_{U^s} ≥ 1/2 has u : ℤ/m → ℂ and v : ℤ/(m + 1) → ℂ with |u|, |v| ≤ 1 and
  |E_{(a, b) ∈ ℤ/m × ℤ/(m + 1)} f(a, b)·u(a)·v(b)| ≥ (1/2)^C, C ≥ (1/2)·log₂((m + 1)/2) -/
def CutNormExponentLowerBound : Prop :=
  ∀ (m : ℕ) [NeZero m] (s : ℕ), 3 ≤ s → ∀ C : ℝ,
    (∀ f : ZMod m × ZMod (m + 1) → ℂ, (∀ z, ‖f z‖ ≤ 1) → 1 / 2 ≤ B0056.gowersNorm s f →
      ∃ (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        (1 / 2 : ℝ) ^ C ≤ ‖𝔼 z, f z * u z.1 * v z.2‖) →
    Real.logb 2 ((m + 1) / 2) / 2 ≤ C

end Statements

end B0069
