import B0004.Statements.Basic

namespace B0004.Statements

open Finset

section Algorithm

variable {V : Type} [DecidableEq V]

def CNF.IsLaw (F : CNF V) (μ : (F.vars → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∀ x, x ∉ F.models → μ x = 0) ∧ ∑ x, μ x = 1

noncomputable def CNF.lawBeta (F : CNF V) (μ : (F.vars → Bool) → ℝ) : ℝ :=
  max (⨆ i, |∑ x, μ x * sgn (x i)|)
    (⨆ p : {p : F.vars × F.vars // p.1 ≠ p.2}, |∑ x, μ x * (sgn (x p.1.1) * sgn (x p.1.2))|)

def CNF.NearYes (F : CNF V) (b : ℝ) : Prop := ∃ μ, F.IsLaw μ ∧ F.lawBeta μ ≤ b

def EqHolds (y : V → Bool) (q : Finset V × Bool) : Prop :=
  decide (Odd (q.1.filter fun v => y v = true).card) = q.2

def Admissible (oracle : Finset (Finset V × Bool) → Option (V → Bool)) : Prop :=
  ∀ sys : Finset (Finset V × Bool), (∃ y, ∀ q ∈ sys, EqHolds y q) →
    ∃ y, oracle sys = some y ∧ ∀ q ∈ sys, EqHolds y q

def exceptionPairs (F : CNF V) : Finset (Clause V × Lit V) :=
  F.biUnion fun c => c.image fun l => (c, l)

def candidates (F : CNF V) (K : ℕ) : Finset (Finset (Clause V × Lit V)) :=
  let pairs := exceptionPairs F
  let subsets := (range (min K pairs.card + 1)).disjiUnion (fun j => pairs.powersetCard j)
    (pairs.pairwise_disjoint_powersetCard.set_pairwise _)
  subsets.filter fun T => ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q

def parityRHS (c : Clause V) : Bool := decide (Odd ((c.filter fun l => l.2 = false).card + 1))

def system (F : CNF V) (T : Finset (Clause V × Lit V)) : Finset (Finset V × Bool) :=
  (T.biUnion fun p => p.1.image fun l => ({l.1}, if l = p.2 then !l.2 else l.2)) ∪
    ((F.filter fun c => ∀ p ∈ T, p.1 ≠ c).image fun c => (c.image Prod.fst, parityRHS c))

def solveA (F : CNF V) (K : ℕ) (oracle : Finset (Finset V × Bool) → Option (V → Bool)) :
    Finset (F.vars → Bool) :=
  (candidates F K).biUnion fun T =>
    match oracle (system F T) with
    | some y => if F.Holds y then {fun i : F.vars => y i} else ∅
    | none => ∅

/-- R0015 Search at bias C/M: an explicit deterministic algorithm with a GF(2) affine-system
  oracle returns a satisfying assignment of every exact 3-CNF that admits a law on its
  solutions with single and pairwise biases at most C/M, using at most the sum over j <= 3C of
  binom(3M, j) oracle calls -/
def SmallBiasSearch : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : CNF V) (C : ℕ)
    (oracle : Finset (Finset V × Bool) → Option (V → Bool)),
    (∀ z ∈ solveA F (3 * C) oracle, z ∈ F.models) ∧
    (F.Exact3 → (candidates F (3 * C)).card ≤ ∑ j ∈ range (3 * C + 1), (3 * F.card).choose j ∧
      (F.NearYes ((C : ℝ) / F.card) → Admissible oracle → (solveA F (3 * C) oracle).Nonempty))

end Algorithm

end B0004.Statements
