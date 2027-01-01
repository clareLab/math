module

public import B0198.Cohomology.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

theorem tameCoboundary : Statements.TameCoboundary := by
  intro G A _ _ φ τ q eq
  constructor
  · intro c d
    simp only [relationError, Pi.add_apply, Finset.sum_add_distrib]
    abel
  · intro b
    have e (m : ℕ) : (∑ i ∈ Finset.range m, (b (τ ^ i) + b τ - b (τ ^ i * τ))) =
        b 1 + m • b τ - b (τ ^ m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, succ_nsmul, pow_succ]
        abel
    simp only [relationError, e, eq, one_mul]
    abel

end B0198.Cohomology
