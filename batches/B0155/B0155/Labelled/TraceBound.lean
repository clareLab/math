module

public import B0155.Labelled.Cost
public import B0155.Representation.RegularTrace

@[expose] public section

namespace B0155

open Matrix Finset

open Classical

noncomputable section

theorem generator_transpositionRates_zero : generator (transpositionRates 0) = 0 := by
  ext σ τ
  simp [generator, transpositionRates]

theorem randomTranspositionTraceBound : RandomTranspositionTraceBound := by
  intro k u hu
  cases k with
  | zero =>
    rw [generator_transpositionRates_zero]
    unfold transitionMatrix
    simp
  | succ n =>
    rw [trace_transitionMatrix_eq_sum]
    have h := sum_exp_sameShapePairs_le (k := n + 1) u hu
    have h2 : ∑ p : SameShape n, Real.exp (-(transpositionEigenvalue p.1.2.1 * u)) =
        ∑ q ∈ sameShapePairs (n + 1), Real.exp (-(transpositionEigenvalue q.2 * u)) :=
      sum_sameShape_eq (n := n) fun w => Real.exp (-(transpositionEigenvalue w * u))
    rw [← h2] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h
    rw [neg_mul]

end

end B0155
