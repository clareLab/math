module

public import B0057.Statements.Main

@[expose] public section

namespace B0133

open Finset B0057 B0057.Statements
open scoped BigOperators ComplexConjugate

def binomialRecurrence (p j : ℕ) : ℕ :=
  if p ≤ j then p * 2 ^ (j - p) else
    2 ^ (j - 1) + ∑ m ∈ (Ico 2 p).attach, p.choose m / p * binomialRecurrence p (m + (j - 1))
termination_by p - j
decreasing_by have := mem_Ico.1 m.2; omega

noncomputable def cubeCorrelationConstant (p k : ℕ) : ℝ :=
  p / 4 * (2 ^ (p + k + 1) * (1 + binomialRecurrence p 1 *
      ∑ i ∈ Ico 1 p, ((p.choose i / p : ℕ) : ℝ) * 2 ^ (i - 1)) + p * (p - 1) * 2 ^ (k + 2))

noncomputable def failureConstant (p k : ℕ) : ℝ :=
  1 / (2 * (2 + 2 ^ (k + 2) * cubeCorrelationConstant p k))

def cubeParameterExponent (k M : ℕ) : ℕ :=
  ∑ d ∈ range k, (d + 1) * (2 * k + 4) * (M + 2 * k + 4) ^ d

namespace Statements

/-- R0325 The strong inverse conjecture for the Gowers U^{k+1} norm fails over F_p for every
  k ≥ p + 3 as in R0271 with an explicit constant of order 4^(−k): let p be a prime and k ≥ p + 3;
  let B_j = p·2^(j − p) for j ≥ p and B_j = 2^(j − 1) + Σ_{m=2}^{p−1} (binom(p, m)/p)·B_{m+j−1}
  for 1 ≤ j < p, let C = (p/4)·(2^(p+k+1)·(1 + B_1·Σ_{i=1}^{p−1} (binom(p, i)/p)·2^(i−1))
  + p(p − 1)·2^(k+2)) and c = 1/(2(2 + 2^(k+2)·C)); then 2^(−(p² + 4p + 2k + 2)) ≤ c
  ≤ 2^(−(2k + 5)), and for every natural number M, real number η and natural number n with
  8(1 + 2C)²(M + 1)²(M + 2k + 4)·p^(M + 2k + 4 + 5D) ≤ η·p^n, where
  D = Σ_{d=0}^{k−1} (d + 1)(2k + 4)(M + 2k + 4)^d, there are f : F_p^n → ℂ with |f| = 1, a
  non-classical polynomial P₀ : F_p^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2), ‖f‖_{U^{k+1}} ≥ p^(−3/2) and a set H of at least
  (1 − η)·p^(nM) tuples h ∈ (F_p^n)^M such that for every h ∈ H, every m with 1 ≤ m ≤ M, every
  non-classical polynomial P : F_p^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and
  every F : ℂ^(F_p^M) → ℂ, E_x |e(P(x)) − F((f(x + a·h))_{a ∈ F_p^M})| ≥ c/m, where
  e(θ) = exp(2πiθ) and a·h = a_1h_1 + ⋯ + a_Mh_M -/
def ExplicitFailurePrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    (1 / (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / (2 : ℝ) ^ (2 * k + 5)) ∧
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
        η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

/-- R0326 The analogue over (Z/p²)^n of the strong inverse conjecture for the Gowers U^{k+1} norm
  fails for every k ≥ 2 as in R0272 with an explicit constant of order 4^(−k): let p be a prime
  and k ≥ 2, and let B_j, C and c be as in R0325; then 2^(−(p² + 4p + 2k + 2)) ≤ c ≤ 2^(−(2k + 5)),
  and for every natural number M, real number η and natural number n with
  8(1 + 2C)²(M + 1)²(M + 2k + 4)·p^(M + 2k + 4 + 5D) ≤ η·p^n, where
  D = Σ_{d=0}^{k−1} (d + 1)(2k + 4)(M + 2k + 4)^d, there are f : (Z/p²)^n → ℂ with |f| = 1, a
  non-classical polynomial P₀ : (Z/p²)^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2), ‖f‖_{U^{k+1}} ≥ p^(−3/2) and a set H of at least
  (1 − η)·p^(2nM) tuples h ∈ ((Z/p²)^n)^M such that for every h ∈ H, every m with 1 ≤ m ≤ M,
  every non-classical polynomial P : (Z/p²)^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P(x))| ≥ 1/m and every F : ℂ^((Z/p²)^M) → ℂ,
  E_x |e(P(x)) − F((f(x + a·h))_{a ∈ (Z/p²)^M})| ≥ c/m, where e(θ) = exp(2πiθ) and
  a·h = a_1h_1 + ⋯ + a_Mh_M -/
def ExplicitFailurePrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    (1 / (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / (2 : ℝ) ^ (2 * k + 5)) ∧
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
        η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

end Statements

end B0133
