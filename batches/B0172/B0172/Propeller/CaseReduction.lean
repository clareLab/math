module

public import B0172.Propeller.Optimality
public import B0172.Propeller.CircularConeBound
public import B0172.Propeller.Inequality
public import B0172.Propeller.ManyCells

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set

theorem propellerEquality_of_four_of_lower_bound
    (h4 : ∀ B : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)), IsPartition B →
      (∀ i, stdGaussian (EuclideanSpace ℝ (Fin 3)) (B i) ≠ 0) →
      (∀ B' : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      ∑ m, ‖moment (B m)‖ ^ 2 < 9 / (8 * π))
    (hlin : ∀ d c : ℕ, d + 1 = c → 5 ≤ c → ∀ B : Fin c → Set (EuclideanSpace ℝ (Fin d)),
      IsPartition B → (∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0) →
      (∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2 → ∀ i,
        415 / 1000 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) +
          15 / 100 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) ^ 2 ≤
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B i)) :
    PropellerEquality := by
  refine propellerEquality_of_lt fun d c hdc hc B hB hnn hmax ↦ ?_
  rcases Nat.lt_or_ge c 5 with h5 | h5
  · obtain rfl : c = 4 := by omega
    obtain rfl : d = 3 := by omega
    exact h4 B hB hnn hmax
  · exact sum_norm_sq_lt_of_five_le
      (fun B hB hnn hmax hF i ↦ mul_sq_norm_moment_le_of_dim_four hB hnn hmax hF i)
      hlin d c hdc h5 B hB hnn hmax

end B0172
