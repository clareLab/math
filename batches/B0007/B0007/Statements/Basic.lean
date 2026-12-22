module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace B0007.Statements

open Finset

abbrev Literal := ℕ × Bool

abbrev CNF := List (List Literal)

abbrev Assignment := ℕ → Bool

def eval (f : CNF) (a : Assignment) : Bool :=
  f.all fun c => c.any fun l => a l.1 == l.2

def Width (f : CNF) (d : ℕ) : Prop := ∀ c ∈ f, c.length ≤ d

def Indexed (f : CNF) (N : ℕ) : Prop := ∀ c ∈ f, ∀ l ∈ c, l.1 < N

def Completes (f : CNF) (V : Finset ℕ) (a : Assignment) : Prop :=
  ∃ b : Assignment, (∀ i, i ∉ V → a i = b i) ∧ eval f b = true

def certificateBound (k d : ℕ) : ℕ := ∑ j ∈ range d, (d - j) * k.choose j

/-- R0022 Short counterexample certificates for two-block QBF: in a CNF of width d with an inner
  block of k variables, every outer assignment with no inner completion has none on a whole
  subcube fixed by at most R_d(k) = sum_{j<d} (d-j)·C(k,j) outer positions occurring in the
  formula -/
def FailedCylinder : Prop :=
  ∀ (f : CNF) (V : Finset ℕ) (d : ℕ) (a : Assignment), Width f d → ¬ Completes f V a →
    ∃ I : Finset ℕ, I.card ≤ certificateBound V.card d ∧ Disjoint I V ∧
      (∀ i ∈ I, ∃ c ∈ f, ∃ l ∈ c, l.1 = i) ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → ¬ Completes f V b

/-- R0023 Universal tests for forall-exists CNFs of width d: for every inner block of k
  variables and index bound N, one set of at most (2(2^(R_d(k))·N+1))^2 outer assignments
  decides, for every width-d CNF with indices below N, whether every outer assignment has an
  inner completion -/
def TwoBlocks : Prop :=
  ∀ (V : Finset ℕ) (d N : ℕ), ∃ tests : Finset Assignment,
    tests.card ≤ (2 * (2 ^ certificateBound V.card d * N + 1)) ^ 2 ∧
      ∀ f : CNF, Width f d → Indexed f N →
        ((∀ a : Assignment, Completes f V a) ↔ ∀ a ∈ tests, Completes f V a)

/-- R0024 Width lower bound for OR encodings: if a width-d CNF has an inner completion exactly
  when one of n inputs is true, with an inner block of k variables, then n <= R_d(k) =
  sum_{j<d} (d-j)·C(k,j) -/
def OrBound : Prop :=
  ∀ (f : CNF) (V Y : Finset ℕ) (d : ℕ), Width f d →
    (∀ a : Assignment, Completes f V a ↔ ∃ i ∈ Y, a i = true) →
      Y.card ≤ certificateBound V.card d

end B0007.Statements
