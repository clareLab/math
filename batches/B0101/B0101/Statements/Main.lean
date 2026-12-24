module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0101

open Finset Filter

inductive ResidueTest (B : ℕ) : ℕ → (ℕ → ℝ) → Prop
  | const {d : ℕ} (hd : d ∈ Icc 1 B) (c : ℝ) : ResidueTest B d fun _ => c
  | branch {d q : ℕ} (hq : 0 < q) (g : ℕ → ℕ → ℝ)
      (hg : ∀ r < q, ResidueTest B (Nat.lcm d q) (g r)) :
      ResidueTest B d fun x => g (x % q) x
  | add {d : ℕ} {f g : ℕ → ℝ} :
      ResidueTest B d f → ResidueTest B d g → ResidueTest B d fun x => f x + g x
  | smul {d : ℕ} (c : ℝ) {f : ℕ → ℝ} : ResidueTest B d f → ResidueTest B d fun x => c * f x

def Reproduces (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (T : Finset ℕ) : Prop :=
  ∀ q ∈ Icc 1 B, ∀ r : ℕ,
    ∑ x ∈ S with x ≡ r [MOD q], w x = (#{x ∈ T | x ≡ r [MOD q]} : ℝ)

def IsCertificate (B n N : ℕ) (Θ : ℕ → Prop) (f : ℕ → ℝ) : Prop :=
  ResidueTest B 1 f ∧ (∀ x ∈ Ico n (n + N), ¬ Θ x → f x ≤ 0) ∧ 0 < ∑ x ∈ Ico n (n + N), f x

def DependsOnlyOnResidues (T : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, (∀ q ∈ T, x ≡ y [MOD q]) → f x = f y

def BoundedReproducingWeights (B : ℕ) (S : Finset ℕ) (a : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ w : ℕ → ℝ, Reproduces B S w S ∧ ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1 + a ∧ (w x ≠ 0 → P x)

def smallPrimeResidues (z x : ℕ) : ℕ → Option ℕ := fun p =>
  if p.Prime ∧ p ≤ z ∧ p ∣ (x ^ 2 + 1) * (x ^ 2 + 3) then some (x % p) else none


namespace Statements

/-- R0234 Positive weights on 4B² − 1 terms of an arithmetic progression reproduce the residue
  counts modulo 1, …, B of an interval: for all natural numbers B ≥ 1, P coprime to every q with
  1 ≤ q ≤ B, N ≥ 4B³ and n, a, there are reals c_0, …, c_{4B²−2} with N/(12B⁴) ≤ c_k ≤ 5N/(6B²)
  such that for all 1 ≤ q ≤ B and r ∈ ℕ the sum of c_k over the k < 4B² − 1 with
  a + Pk ≡ r (mod q) equals the number of x ∈ [n, n + N) with x ≡ r (mod q) -/
def ProgressionReproduction : Prop :=
  ∀ B P N n a : ℕ, 1 ≤ B → (∀ q ∈ Icc 1 B, Nat.Coprime P q) → 4 * B ^ 3 ≤ N →
    ∃ c : ℕ → ℝ,
      (∀ k < 4 * B ^ 2 - 1,
        (N : ℝ) / (12 * (B : ℝ) ^ 4) ≤ c k ∧ c k ≤ 5 * (N : ℝ) / (6 * (B : ℝ) ^ 2)) ∧
      ∀ q ∈ Icc 1 B, ∀ r : ℕ,
        ∑ k ∈ range (4 * B ^ 2 - 1) with a + P * k ≡ r [MOD q], c k =
          (#{x ∈ Ico n (n + N) | x ≡ r [MOD q]} : ℝ)

/-- R0235 Moduli that certificates by residue tests of bounded modulus must read: residue tests of
  modulus B are the elements of C(1), where the classes C(d) are the least classes of functions
  ℕ → ℝ that contain every constant when 1 ≤ d ≤ B, contain x ↦ g_{x mod q}(x) whenever q ≥ 1 and
  g_0, …, g_{q−1} ∈ C(lcm(d, q)), and are closed under sums and real multiples; a certificate of
  modulus B for a property Θ on [n, n + N) is a residue test f of modulus B with f(x) ≤ 0 at every
  x ∈ [n, n + N) failing Θ and Σ_{n ≤ x < n + N} f(x) > 0; f reads only a set T if f(x) = f(y)
  whenever x ≡ y (mod q) for all q ∈ T; (i) for all natural numbers B ≥ 1, P ≥ 1 coprime to every q
  with 1 ≤ q ≤ B, N ≥ 4B²P and n, r and every property Θ that fails at every x ∈ [n, n + N) with
  x ≡ r (mod P), there is no certificate of modulus B for Θ on [n, n + N); (ii) for all natural
  numbers B ≥ 1, N ≥ 4B³ and n, every set T ⊆ [1, B], every property Θ and every certificate f of
  modulus B for Θ on [n, n + N) that reads only T, every prime p with 4B²p ≤ N such that Θ fails at
  every x ∈ [n, n + N) of some residue class mod p divides some element of T; (iii) for B, N, n, T,
  Θ and f as in (ii), every finite set S of primes p with 4B²p ≤ N such that Θ fails at every
  x ∈ [n, n + N) of some residue class mod p, and with pp' > B for all distinct p, p' ∈ S, has
  #S ≤ #T; (iv) let B ≥ 1, N ≥ 4B³, n, T ⊆ [1, B], F : ℕ → ℕ, and let S be a finite set of primes
  p ≤ B such that for each p ∈ S whether p divides F(x) depends only on x mod p, there is r with
  p | F(x) for all x ∈ [n, n + N) with x ≡ r (mod p), and at most 6N/p of the x ∈ [n, n + N) have
  p | F(x), and such that Σ_{p ∈ S} 1/p ≤ 1/12; then a certificate of modulus B for "no p ∈ S
  divides F(x)" on [n, n + N) that reads only T exists if and only if every p ∈ S divides some
  element of T -/
def CertificateModuli : Prop :=
  (∀ (B P N n r : ℕ) (Θ : ℕ → Prop), 1 ≤ B → 0 < P → (∀ q ∈ Icc 1 B, Nat.Coprime P q) →
    4 * B ^ 2 * P ≤ N → (∀ x ∈ Ico n (n + N), x ≡ r [MOD P] → ¬ Θ x) →
    ∀ f : ℕ → ℝ, ¬ IsCertificate B n N Θ f) ∧
  (∀ (B N n : ℕ) (T : Finset ℕ) (Θ : ℕ → Prop) (f : ℕ → ℝ), 1 ≤ B → 4 * B ^ 3 ≤ N →
    T ⊆ Icc 1 B → IsCertificate B n N Θ f → DependsOnlyOnResidues T f →
    ∀ p r : ℕ, p.Prime → 4 * B ^ 2 * p ≤ N →
      (∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → ¬ Θ x) → ∃ q ∈ T, p ∣ q) ∧
  (∀ (B N n : ℕ) (S T : Finset ℕ) (Θ : ℕ → Prop) (f : ℕ → ℝ), 1 ≤ B → 4 * B ^ 3 ≤ N →
    T ⊆ Icc 1 B → IsCertificate B n N Θ f → DependsOnlyOnResidues T f →
    (∀ p ∈ S, p.Prime ∧ 4 * B ^ 2 * p ≤ N ∧
      ∃ r, ∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → ¬ Θ x) →
    (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → B < p * p') → #S ≤ #T) ∧
  ∀ (B N n : ℕ) (S T : Finset ℕ) (F : ℕ → ℕ), 1 ≤ B → 4 * B ^ 3 ≤ N → T ⊆ Icc 1 B →
    (∀ p ∈ S, p.Prime ∧ p ≤ B) →
    (∀ p ∈ S, ∀ x y, x ≡ y [MOD p] → (p ∣ F x ↔ p ∣ F y)) →
    (∀ p ∈ S, ∃ r, ∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → p ∣ F x) →
    (∀ p ∈ S, (#{x ∈ Ico n (n + N) | p ∣ F x} : ℝ) ≤ 6 * N / p) →
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1 / 12 →
    ((∃ f : ℕ → ℝ, IsCertificate B n N (fun x => ∀ p ∈ S, ¬ p ∣ F x) f ∧
        DependsOnlyOnResidues T f) ↔ ∀ p ∈ S, ∃ q ∈ T, p ∣ q)

/-- R0236 Residue tests of modulus B certify neither primes nor prime values of x² + 1 or x² + 3 in
  intervals of length polynomial in B: with certificates of modulus B as in R0235, for all natural
  numbers B ≥ 1, n > 2B and N ≥ 8B³ there is no certificate of modulus B for primality on
  [n, n + N), and for all sufficiently large B and all natural numbers n > 2B and N ≥ 8B³ there is
  no certificate of modulus B for primality of x² + 1 on [n, n + N), nor, when N ≥ 32B⁴, for "x² + 1
  or x² + 3 is prime" on [n, n + N) -/
def LandauProblems : Prop :=
  (∀ B n N : ℕ, 1 ≤ B → 2 * B < n → 8 * B ^ 3 ≤ N → ∀ f : ℕ → ℝ,
    ¬ IsCertificate B n N Nat.Prime f) ∧
  ∀ᶠ B : ℕ in atTop, ∀ n N : ℕ, 2 * B < n → 8 * B ^ 3 ≤ N → ∀ f : ℕ → ℝ,
    ¬ IsCertificate B n N (fun x => (x ^ 2 + 1).Prime) f ∧
    (32 * B ^ 4 ≤ N →
      ¬ IsCertificate B n N (fun x => (x ^ 2 + 1).Prime ∨ (x ^ 2 + 3).Prime) f)

/-- R0237 Weights in [0, 1 + a] on composite values reproduce residue counts modulo 1, …, B in four
  Landau-type problems: with residue tests of modulus B as in R0235, let ρ_z(x) be the function
  sending a prime p ≤ z dividing (x² + 1)(x² + 3) to x mod p and every other natural number to
  "none"; for every real 0 < a ≤ 1 and every natural number d ≥ 128/a², for all sufficiently large
  B, (i) for every N ≥ B^(2 + 200d(⌊log₂ B⌋ + 1)) each of the following sets S carries weights
  w : S → [0, 1 + a], nonzero only at the stated x, such that for all 1 ≤ q ≤ B and r ∈ ℕ the sum of
  w over the x ∈ S with x ≡ r (mod q) equals the number of x ∈ S with x ≡ r (mod q):
  S = (N², (N + 1)²) with x composite; S = [N, 2N) with x² + 1 and x² + 3 both composite; for every
  k ∈ ℕ, S = [N, 2N) with x and x + k both composite; for every M ≥ 3N, S = [N, 2N) with x and M − x
  both composite; (ii) for all natural numbers n, N, z with z ≤ B, N ≥ B^(2 + 200d(⌊log₂ B⌋ + 1))
  and n > B^(2d) there is w on [n, n + N) with values in [0, 1 + a] such that w(x) ≠ 0 implies that
  x² + 1 and x² + 3 are not both prime, w(x) ≠ 0 and ρ_z(x) = none at every p imply that both are
  composite, and for every family (f_β) of residue tests of modulus B indexed by the functions β
  from ℕ to ℕ ∪ {none}, Σ_{n ≤ x < n + N} w(x) f_{ρ_z(x)}(x) = Σ_{n ≤ x < n + N} f_{ρ_z(x)}(x) -/
def CompositeReproducingWeights : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ d : ℕ, 128 / a ^ 2 ≤ d →
    ∀ᶠ B : ℕ in atTop,
      (∀ N ≥ B ^ (2 + 200 * d * (Nat.log 2 B + 1)),
        BoundedReproducingWeights B (Ioo (N ^ 2) ((N + 1) ^ 2)) a (fun x => ¬ x.Prime) ∧
        BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime) ∧
        (∀ k : ℕ, BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ x.Prime ∧ ¬ (x + k).Prime)) ∧
        ∀ M ≥ 3 * N, BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ x.Prime ∧ ¬ (M - x).Prime)) ∧
      ∀ n N z : ℕ, z ≤ B → B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N → B ^ (2 * d) < n →
        ∃ w : ℕ → ℝ,
          (∀ x ∈ Ico n (n + N), 0 ≤ w x ∧ w x ≤ 1 + a ∧
            (w x ≠ 0 → ¬ ((x ^ 2 + 1).Prime ∧ (x ^ 2 + 3).Prime)) ∧
            (smallPrimeResidues z x = (fun _ => none) → w x ≠ 0 →
              ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime)) ∧
          ∀ f : (ℕ → Option ℕ) → ℕ → ℝ, (∀ β, ResidueTest B 1 (f β)) →
            ∑ x ∈ Ico n (n + N), w x * f (smallPrimeResidues z x) x =
              ∑ x ∈ Ico n (n + N), f (smallPrimeResidues z x) x

end Statements

end B0101
