module

public import B0053.Statements.Main

@[expose] public section

namespace B0094

open B0053

inductive TestRun {n : ℕ} (k : ℕ) (T₀ : Family n) : Family n → ℕ → ℕ → Prop
  | start : TestRun k T₀ T₀ 0 0
  | pass {T : Family n} {q f : ℕ} (C : Finset (Fin n)) (s : Partial C) :
      TestRun k T₀ T q f → T C s → IntegerExtendable k T C s → TestRun k T₀ T (q + 1) f
  | fail {T : Family n} {q f : ℕ} (C : Finset (Fin n)) (s : Partial C) :
      TestRun k T₀ T q f → T C s → ¬ IntegerExtendable k T C s →
        TestRun k T₀
          (consistencyClosure k fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩)
          (q + 1) (f + 1)

open Classical in
inductive DeletionRun {n : ℕ} (k : ℕ) (T₀ : Family n) : Family n → ℕ → Prop
  | start : DeletionRun k T₀ T₀ 0
  | delete {T : Family n} {g : ℕ} (C : Finset (Fin n)) (s : Partial C) :
      DeletionRun k T₀ T g → T C s → ¬ operator k T C s →
        DeletionRun k T₀ (fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩)
          (if IntegerExtendable k T C s then g else g + 1)

namespace Statements

/-- R0222 One width-three CNF for every k: exact rounds and collapse of round 1 for k ≥ 3, bounds
  for single tests and single deletions: for all t ≥ 1 and N ≥ 1200 there is an unsatisfiable CNF of
  width at most 3, each variable occurring at most 5 times, with between tN² and 2¹⁸·tN² variables
  and clauses, such that for every k ≥ 1 with 1200k ≤ N, where a test run starts from round 0 of
  R0034 and repeatedly tests a member s of the current family, the test passing and leaving the
  family unchanged if s passes ℤ-affine k-consistency on the family pinned at s and otherwise
  failing and replacing the family by the k-consistency closure of its other members, and a deletion
  run starts from the partial assignments of at most k variables that satisfy every clause they
  cover and repeatedly removes one member that the operator of R0103 removes from the current
  family, counting the removals of members that fail ℤ-affine k-consistency on the family pinned at
  them: round t − 1 of R0034 and iterate t − 1 of that operator on these partial assignments are
  nonempty after adding any clauses that hold whenever each new variable equals a fixed function of
  at most N/(1200k) original variables; for every 1 ≤ b ≤ N/(1200k), h = ⌊⌊N/100⌋/(6kb)⌋ − 1 is at
  least 1 and, after adding any such clauses with at most b original variables per new variable,
  every test run ending in the empty family has at least (t − 1)h + 1 failed tests and every
  deletion run ending in the empty family has at least (t − 1)h + 1 counted removals; for b = 1,
  4800kh ≥ N; for k ≥ 3, after adding any clauses on the original and any new variables, round t and
  iterate t are empty, some test run ending in the empty family has at most (t − 1)N + 1 tests, all
  failed, and some deletion run ends in the empty family; for k = 3, round 1 is empty after adding
  suitable clauses that hold whenever each of at most 294914·tN² new variables equals a fixed
  function of at most 49153·N original variables; and for k ≥ 4, round 1 is empty after adding
  suitable clauses that hold whenever each of tN new variables equals a fixed function of at most
  ⌈N/(k − 3)⌉ original variables -/
def UniformWidthThreeHierarchy : Prop :=
  ∀ t N : ℕ, 1 ≤ t → 1200 ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      t * N ^ 2 ≤ F.length ∧ F.length ≤ 2 ^ 18 * (t * N ^ 2) ∧
      ∀ k : ℕ, 1 ≤ k → 1200 * k ≤ N →
        (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
          ¬ Vanishes (rounds (extend F G) k (t - 1)) ∧
            ¬ Vanishes ((operator k)^[t - 1] (partialSolutions (extend F G) k))) ∧
        (∀ b : ℕ, 1 ≤ b → b ≤ N / (1200 * k) →
          1 ≤ N / 100 / (6 * k * b) - 1 ∧
          ∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m b G →
            (∀ (T : Family (n + m)) (q f : ℕ), TestRun k (rounds (extend F G) k 0) T q f →
              Vanishes T → (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ f) ∧
            ∀ (T : Family (n + m)) (g : ℕ),
              DeletionRun k (partialSolutions (extend F G) k) T g →
              Vanishes T → (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ g) ∧
        N ≤ 4800 * k * (N / 100 / (6 * k) - 1) ∧
        (3 ≤ k → ∀ (m : ℕ) (G : CNF (n + m)),
          Vanishes (rounds (extend F G) k t) ∧
          Vanishes ((operator k)^[t] (partialSolutions (extend F G) k)) ∧
          (∃ (T : Family (n + m)) (q : ℕ), TestRun k (rounds (extend F G) k 0) T q q ∧
            Vanishes T ∧ q ≤ (t - 1) * N + 1) ∧
          ∃ (T : Family (n + m)) (g : ℕ),
            DeletionRun k (partialSolutions (extend F G) k) T g ∧ Vanishes T) ∧
        (k = 3 → ∃ (m : ℕ) (G : CNF (n + m)), m ≤ 294914 * (t * N ^ 2) ∧
          BoundedDefinitions n m (49153 * N) G ∧ Vanishes (rounds (extend F G) k 1)) ∧
        (4 ≤ k → ∃ G : CNF (n + t * N),
          BoundedDefinitions n (t * N) ((N + (k - 3) - 1) / (k - 3)) G ∧
            Vanishes (rounds (extend F G) k 1))

end Statements

end B0094
