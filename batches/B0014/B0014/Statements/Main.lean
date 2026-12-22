module

public import B0014.Statements.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

namespace B0014.Statements

open Filter Topology

def WithHighProb (Ω : ℕ → Type) (E : ∀ n, Ω n → Prop) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ n, (1 - ε n) * (Nat.card (Ω n) : ℝ) ≤ (Nat.card {ω : Ω n // E n ω} : ℝ)

noncomputable abbrev clauseCount (α : ℝ) (n : ℕ) : ℕ := ⌊α * n⌋₊

/-- R0045 Exponential size for refuting random b-CNFs over products of degree b−1: for all b ≥ 3 and
  α > 0 there is c > 0 such that, with probability tending to 1 over ⌊αn⌋ independent uniform scopes
  of b distinct variables among n, for every choice of signs, every set of products of functions
  {0,1}^n → F_2 each of degree at most b−1 over which the b-CNF has a refutation has at least e^(cn)
  nonzero members; such a refutation ends with the constant 1, and each line other than a clause
  axiom, the indicator of the assignments falsifying a clause, is an F_2-linear combination of
  members of the set and, for some at most two strictly earlier lines, vanishes wherever all of them
  vanish -/
def FixedWidthSeparation : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α →
    ∃ c : ℝ, 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (products : Finset (BoolFun n)),
          ScalarSpanRefutation (axioms S σ) (factorDeg := b - 1) products →
            Real.exp (c * n) ≤ productCount products

/-- R0046 Exponential size for refuting random b-CNFs with polynomial coefficients and a-ary rules:
  for all b ≥ 3 and α > 0 there are μ, c > 0 such that, with probability tending to 1 over ⌊αn⌋
  independent uniform scopes of b distinct variables among n, for every choice of signs and every
  arity a ≥ 2 with a^b ≤ n, every set of products of functions {0,1}^n → F_2 each of degree at most
  b−1 over which the b-CNF has a refutation has at least e^(cn/a^b)/2 nonzero members; such a
  refutation ends with the constant 1, and each line other than a clause axiom, the indicator of the
  assignments falsifying a clause, is Σ_T H_T·T over the set with every H_T of degree at most
  ⌊μn/a⌋ and, for some at most a strictly earlier lines and some at most ⌊μn⌋ clause axioms,
  vanishes wherever all of them vanish -/
def SharedProductsBound : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, 0 < α →
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        ∀ (σ : Signing n (clauseCount α n)) (a : ℕ), 2 ≤ a → a ^ b ≤ n →
          ∀ products : Finset (BoolFun n),
            CoefficientSpanRefutation (axioms S σ) (arity := a) (clauses := ⌊μ * n⌋₊)
                (factorDeg := b - 1) (coeffDeg := ⌊μ * n / a⌋₊) products →
              c * n / a ^ b ≤ Real.log (2 * productCount products)

def RandomUnsatisfiable : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ α : ℝ, Real.log 2 / -Real.log (1 - 1 / 2 ^ b) < α →
    WithHighProb (fun n => Scopes n b (clauseCount α n) × Signing n (clauseCount α n))
      fun _ p => Unsatisfiable (axioms p.1 p.2)

def LinearFactorsComplete : Prop :=
  ∀ (n b m : ℕ) (S : Scopes n b m) (σ : Signing n m), Unsatisfiable (axioms S σ) →
    ∃ products : Finset (BoolFun n),
      ScalarSpanRefutation (axioms S σ) (factorDeg := 1) products ∧ productCount products ≤ 2 ^ n

def WidthFactorsShort : Prop :=
  ∀ (n b m : ℕ) (S : Scopes n b m) (σ : Signing n m), Unsatisfiable (axioms S σ) →
    ∃ products : Finset (BoolFun n),
      ScalarSpanRefutation (axioms S σ) (factorDeg := b) products ∧ productCount products ≤ m

end B0014.Statements
