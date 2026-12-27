module

public import B0141.LogMass
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

theorem cardFactors_eq_sum (m : ℕ) :
    (ArithmeticFunction.cardFactors m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  simp only [Nat.cast_sum]

theorem cardFactors_mul_le {m : ℕ} (hm : 0 < m) (T : ℝ)
    (sq : ∀ p ∈ m.primeFactors, Real.log p < T → m.factorization p = 1) :
    (ArithmeticFunction.cardFactors m : ℝ) * T ≤
      Real.log m + ∑ p ∈ m.primeFactors, (if Real.log p < T then T - Real.log p else 0) := by
  rw [cardFactors_eq_sum, sum_mul, ← sum_logPart hm, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  unfold logPart
  split
  · rename_i h
    rw [sq p hp h]
    norm_num
  · rename_i h
    push Not at h
    have : (0:ℝ) ≤ m.factorization p := Nat.cast_nonneg _
    nlinarith

end
end B0141
