module

public import B0010.Statements.Basic

@[expose] public section

namespace B0010.Statements

/-- R0034 Synchronous rounds for cohomological k-consistency: call a family of partial
  assignments k-consistent when it is closed under restriction and extends each member on
  fewer than k variables to every further variable, and call its largest k-consistent
  subfamily its k-consistency closure; round 0 is the closure of the partial assignments of at
  most k variables that satisfy every clause they cover, and round r + 1 is the closure of the
  members s of round r for which some integer weighting supported on round r, equal to the
  indicator of s on the set of s, has agreeing marginals on U ∩ W for every two sets U, W of
  at most k variables; then for every CNF some round is empty exactly when there is no
  nonempty k-consistent family of partial assignments of at most k variables that satisfy
  every clause they cover in which every member s has an integer weighting supported on the
  family, equal to the indicator of s on the set of s, with agreeing marginals on U ∩ W for
  every two sets U, W of at most k variables -/
def SynchronousRoundsAgree : Prop :=
  ∀ (n : ℕ) (F : CNF n) (k : ℕ),
    (∃ r : ℕ, RejectsWithin F k r) ↔ ¬ CohomologicallyConsistent F k

/-- R0035 Round hierarchy with collapse: for a constant c and all k ≥ 5, t ≥ 2 and N ≥ 1200k
  there is an unsatisfiable CNF with between tN²/c and c·tN² variables and clauses, clauses of
  width at most 3 and each variable occurring at most 5 times, whose round t for cohomological
  k-consistency (as in R0034) is empty while round t−1 is not, whose round t−1 stays nonempty
  after adding any clauses that hold whenever each new variable equals a fixed function of at
  most N/(1200k) original variables, and whose round 1 is empty after adding suitable such
  clauses with at most ⌈N/(k−4)⌉ original variables per new variable -/
def RoundHierarchyWithCollapse : Prop :=
  ∃ c : ℕ, ∀ k t N : ℕ, 5 ≤ k → 2 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ c * n ∧ n ≤ c * (t * N ^ 2) ∧
      t * N ^ 2 ≤ c * F.length ∧ F.length ≤ c * (t * N ^ 2) ∧
      RejectsInExactly F k t ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ RejectsWithin (extend F G) k (t - 1)) ∧
      ∃ (m : ℕ) (G : CNF (n + m)),
        BoundedDefinitions n m ((N + (k - 4) - 1) / (k - 4)) G ∧
          RejectsWithin (extend F G) k 1

end B0010.Statements
