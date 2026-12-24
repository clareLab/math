module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace B0087

open Finset Equiv Module Submodule

inductive SubsetQueryTree (W : Type*) (A : Type*)
  | output (a : W) : SubsetQueryTree W A
  | query (a : W) (next : A → SubsetQueryTree W A) : SubsetQueryTree W A

namespace SubsetQueryTree

variable {W : Type*} {A : Type*}

def Identifies (v : W → A → ℝ) (x : W) : SubsetQueryTree W A → ℕ → Prop
  | output a, _ => x = a
  | query a _, 0 => x = a
  | query a next, q + 1 => ∀ j, v a j = 1 → v x j = 0 → Identifies v x (next j) q

end SubsetQueryTree

section Learning

variable {W : Type*} {A : Type*}

def CounterexamplesSuffice (v : W → A → ℝ) (F : Finset W) (q : ℕ) : Prop :=
  ∃ T : SubsetQueryTree W A, ∀ x ∈ F, T.Identifies v x q

noncomputable def spanFinrank (v : W → A → ℝ) (F : Finset W) : ℕ :=
  finrank ℝ (span ℝ (v '' (F : Set W)))

def SupportClosed (v : W → A → ℝ) (F : Finset W) : Prop :=
  ∀ a, (∀ j, v a j ≠ 0 → ∃ w ∈ F, v w j ≠ 0) → a ∈ F

end Learning

section Permutations

variable {I : Type*}

noncomputable def permVector [DecidableEq I] (p : Perm I) : I × I → ℝ :=
  fun c => p.permMatrix ℝ c.1 c.2

def Avoids (H : Finset (I × I)) (p : Perm I) : Prop :=
  ∀ i, (i, p i) ∉ H

open scoped Classical in
noncomputable def avoiding [Fintype I] [DecidableEq I] (H : Finset (I × I)) : Finset (Perm I) :=
  univ.filter fun p => Avoids H p

open scoped Classical in
noncomputable def usedPositions [Fintype I] (C : Set (Perm I)) : Finset (I × I) :=
  univ.filter fun c => ∃ p ∈ C, p c.1 = c.2

end Permutations

inductive QueryTree (I : Type*)
  | output (p : Perm I) : QueryTree I
  | query (i j : I) (next : Bool → QueryTree I) : QueryTree I

namespace QueryTree

variable {I : Type*} [DecidableEq I]

def result (p : Perm I) : QueryTree I → Perm I
  | output a => a
  | query i j next => result p (next (decide (p i = j)))

def queries (p : Perm I) : QueryTree I → ℕ
  | output _ => 0
  | query i j next => queries p (next (decide (p i = j))) + 1

def negatives (p : Perm I) : QueryTree I → ℕ
  | output _ => 0
  | query i j next => negatives p (next (decide (p i = j))) + if p i = j then 0 else 1

end QueryTree

namespace Statements

/-- R0197 Subset queries learn a support-closed set of nonzero 0/1 vectors with the span
  dimension minus one counterexamples: for every set W, every finite set A and every
  v : W → {0,1}^A ∖ {0} with supp v(a) ⊄ supp v(b) for all a ≠ b in W such that every
  coordinatewise nonnegative z in the real span of v(W) lies in the real span of the v(w) with
  supp v(w) ⊆ supp z, and for every nonempty finite F ⊆ W containing every a ∈ W with
  supp v(a) ⊆ ⋃_{w ∈ F} supp v(w), the least q such that some deterministic adaptive learner
  asking subset queries supp v(g), g ∈ W, for the target supp v(x), each answered no with an
  arbitrary counterexample in supp v(g) ∖ supp v(x), outputs every x ∈ F after at most q
  counterexamples is dim span {v(w) : w ∈ F} − 1 -/
def SubsetQueriesOnClosedSets : Prop :=
  ∀ (W A : Type) [Fintype A] (v : W → A → ℝ), (∀ w j, v w j = 0 ∨ v w j = 1) →
    (∀ w, v w ≠ 0) → (∀ a b, a ≠ b → ∃ j, v a j = 1 ∧ v b j = 0) →
    (∀ z ∈ span ℝ (Set.range v), (∀ j, 0 ≤ z j) →
      z ∈ span ℝ (v '' {w | ∀ j, z j = 0 → v w j = 0})) →
    ∀ F : Finset W, F.Nonempty → SupportClosed v F →
      IsLeast {q | CounterexamplesSuffice v F q} (spanFinrank v F - 1)

/-- R0198 Subset queries learn a permutation avoiding forbidden positions with the span
  dimension of the permutation matrices avoiding them minus one counterexamples, (n − 1)² with
  no forbidden position: for every finite set I with n ≥ 1 elements, in the learning of R0197
  with W the permutations of I and v(p) the permutation matrix of p, where a query g ≠ x is
  answered by a position (i, g(i)) with x(i) ≠ g(i), for every H ⊆ I × I such that the set P_H
  of the permutations x of I with (i, x(i)) ∉ H for all i is nonempty, the least number of
  counterexamples that suffices for P_H is the dimension of the real span of the permutation
  matrices of the members of P_H minus one, and for all permutations of I it is (n − 1)² -/
def SubsetQueriesWithForbiddenPositions : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    (∀ H : Finset (I × I), (∃ p, Avoids H p) →
      IsLeast {q | CounterexamplesSuffice permVector (avoiding H) q}
        (spanFinrank permVector (avoiding H) - 1)) ∧
    IsLeast {q | CounterexamplesSuffice permVector (univ : Finset (Perm I)) q}
      ((Fintype.card I - 1) ^ 2)

/-- R0199 Edge queries learn a permutation avoiding forbidden positions: for every finite set I
  with n elements, with p avoiding H ⊆ I × I when (i, p(i)) ∉ H for all i, for every H avoided
  by some permutation of I every tree of queries whether p(i) = j that outputs every
  permutation p of I avoiding H gives at least C(n,2) − |H| answers no on the run of some such
  p; for every set C of permutations of I whose members together use E positions (i, p(i)) some
  tree of such queries outputs every p ∈ C after at most (E − n)/2 queries, hence every p
  avoiding a given H after at most (n(n − 1) − |H|)/2 queries; and for every finite set Y and
  every λ : I → Y the least number of queries that always suffices for the permutations p of I
  with λ ∘ p = λ is Σ_y C(m_y, 2), m_y = |λ⁻¹(y)| -/
def EdgeQueriesWithForbiddenPositions : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    (∀ (H : Finset (I × I)) (T : QueryTree I), (∃ p, Avoids H p) →
      (∀ p, Avoids H p → T.result p = p) →
        ∃ p, Avoids H p ∧ (Fintype.card I).choose 2 ≤ H.card + T.negatives p) ∧
    (∀ C : Set (Perm I), ∃ T : QueryTree I, ∀ p ∈ C,
      T.result p = p ∧ 2 * T.queries p + Fintype.card I ≤ (usedPositions C).card) ∧
    (∀ H : Finset (I × I), ∃ T : QueryTree I, ∀ p, Avoids H p →
      T.result p = p ∧ 2 * T.queries p + H.card ≤ Fintype.card I * (Fintype.card I - 1)) ∧
    ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (lab : I → Y) (q : ℕ),
      (∃ T : QueryTree I, ∀ p, (∀ i, lab (p i) = lab i) → T.result p = p ∧ T.queries p ≤ q) ↔
        ∑ y, ((univ.filter fun i => lab i = y).card).choose 2 ≤ q

end Statements

end B0087
