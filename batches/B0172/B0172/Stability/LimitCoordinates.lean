module

public import B0172.Stability.Coordinates
public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable def tailBound (N : ℕ) : ℝ := √(√(161280 / ((N : ℝ) + 1) ^ 3))

def IsLimitCoordinates (c : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → c i j = 0) ∧
  (∀ N, ∑ i : Fin N, ‖coordinateVector c N i‖ ^ 2 ≤ 9 / (8 * Real.pi)) ∧
  (∀ N, 9 / (8 * Real.pi) - tailBound N ≤
    ∫ x, maxInner (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c N i) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin N))) ∧
  (∀ N, ‖∑ i : Fin N, coordinateVector c N i‖ ^ 2 ≤ tailBound N) ∧
  (∀ N (i j : Fin N), i ≠ j → ⟪coordinateVector c N i, coordinateVector c N j⟫ ≤ 0)

theorem tailBound_nonneg (N : ℕ) : 0 ≤ tailBound N := Real.sqrt_nonneg _

theorem tailBound_pow_four (N : ℕ) : tailBound N ^ 4 = 161280 / ((N : ℝ) + 1) ^ 3 := by
  rw [tailBound, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem sum_range_mul_eq_of_lt {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0) {i l N : ℕ}
    (hi : i < N) : ∑ j ∈ range N, c i j * c l j = ∑ j ∈ range (i + 1), c i j * c l j := by
  refine (sum_subset (range_subset_range.2 (by omega)) fun j hj hj' ↦ ?_).symm
  have : i < j := by simp at hj hj'; omega
  rw [hc i j this, zero_mul]

theorem inner_coordinateVector_eq {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0) {i l N N' : ℕ}
    (hi : i < N) (hi' : i < N') :
    ⟪coordinateVector c N i, coordinateVector c N l⟫ =
      ⟪coordinateVector c N' i, coordinateVector c N' l⟫ := by
  rw [inner_coordinateVector, inner_coordinateVector, sum_range_mul_eq_of_lt hc hi,
    sum_range_mul_eq_of_lt hc hi']

theorem norm_coordinateVector_sq_eq {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0)
    {i N N' : ℕ} (hi : i < N) (hi' : i < N') :
    ‖coordinateVector c N i‖ ^ 2 = ‖coordinateVector c N' i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_coordinateVector_eq hc hi hi']

end B0172
