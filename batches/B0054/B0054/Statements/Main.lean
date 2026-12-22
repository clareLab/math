module

public import B0053.Statements.Main

@[expose] public section

namespace B0054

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

namespace Statements

/-- R0115 Refutation by adaptive single tests in width three needs (t − 1)h + 1 failed tests, and
  (t − 1)N + 1 tests suffice for k ≥ 3: for all k ≥ 1, t ≥ 1 and N ≥ 1200k there is a CNF of width
  at most 3, each variable occurring at most 5 times, with between tN² and 2¹⁸·tN² variables, such
  that, where a test run on a CNF starts from its round 0 of R0034 and repeatedly tests a member s
  of the current family, the test passing and leaving the family unchanged if s passes ℤ-affine
  k-consistency on the family pinned at s, and otherwise failing and replacing the family by the
  k-consistency closure of its other members: for every 1 ≤ b ≤ N/(1200k), h = ⌊⌊N/100⌋/(6kb)⌋ − 1
  is at least 1 and, after adding any clauses that hold whenever each new variable equals a fixed
  function of at most b original variables, every test run ending in the empty family has at least
  (t − 1)h + 1 failed tests; for b = 1, 4800kh ≥ N; and for k ≥ 3, after adding any clauses on the
  original and any new variables, some test run ending in the empty family has at most (t − 1)N + 1
  tests, all failed -/
def AdaptiveSingleTests : Prop :=
  ∀ k t N : ℕ, 1 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧ t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      (∀ b : ℕ, 1 ≤ b → b ≤ N / (1200 * k) →
        1 ≤ N / 100 / (6 * k * b) - 1 ∧
        ∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m b G →
          ∀ (T : Family (n + m)) (q f : ℕ), TestRun k (rounds (extend F G) k 0) T q f →
            Vanishes T → (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ f) ∧
      N ≤ 4800 * k * (N / 100 / (6 * k) - 1) ∧
      (3 ≤ k → ∀ (m : ℕ) (G : CNF (n + m)),
        ∃ (T : Family (n + m)) (q : ℕ), TestRun k (rounds (extend F G) k 0) T q q ∧
          Vanishes T ∧ q ≤ (t - 1) * N + 1)

end Statements

end B0054
