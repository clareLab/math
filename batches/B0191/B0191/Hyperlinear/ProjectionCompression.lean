module

public import B0191.Hyperlinear.SpectralRank

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {r y : ComplexMatrix d}

theorem projection_compression_distance (hr : star r = r) (hr' : r * r = r)
    (hy : star y = y) :
    ‖matrixVector (r * y * r - y)‖ ^ 2 ≤ 4 * ‖matrixVector ((1 - r) * y)‖ ^ 2 := by
  have he : ‖matrixVector (y * (1 - r))‖ = ‖matrixVector ((1 - r) * y)‖ := by
    rw [← matrixVector_star_norm, star_mul, star_sub, star_one, hr, hy]
  have h := matrixVector_contraction (projection_contraction hr hr') (y * (1 - r))
  rw [he] at h
  have ht := matrixVector_add_sq_le ((1 - r) * y) (r * (y * (1 - r)))
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub,
    show y - r * y * r = (1 - r) * y + r * (y * (1 - r)) by
      rw [sub_mul, one_mul, mul_sub, mul_one, mul_sub, ← mul_assoc]; abel]
  linarith only [h, ht]

theorem exists_projection_compression (hr : star r = r) (hr' : r * r = r)
    (hy : star y = y) (hy' : y * y = y) :
    ∃ p : ComplexMatrix d, star p = p ∧ p * p = p ∧ r * p = p ∧
      ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector y‖ ^ 2 ∧
      ‖matrixVector (p - y)‖ ^ 2 ≤ 36 * ‖matrixVector ((1 - r) * y)‖ ^ 2 := by
  have hx : (r * y * r).IsHermitian := by
    change star (r * y * r) = r * y * r
    rw [star_mul, star_mul, hr, hy, mul_assoc]
  have hrx : r * (r * y * r) = r * y * r := by rw [← mul_assoc, ← mul_assoc, hr']
  have ht : (1 / 2 : ℝ) ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3) := by
    constructor <;> norm_num
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hp := Spectral.cut_projection (r * y * r) (1 / 2)
  refine ⟨_, hp.1, hp.2, mul_cut_eq hx hrx hs, matrixVector_projection_mono hp.1 hp.2 hy hy'
    ((rank_cut_le hx hs).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _))), ?_⟩
  have hb : ‖matrixVector (spectralCut (1 / 2) (r * y * r) - y)‖ ^ 2 ≤
      9 * ‖matrixVector (r * y * r - y)‖ ^ 2 := by
    rw [matrixVector_sq_eq, matrixVector_sq_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Spectral.hilbertSchmidtSq_cut_sub_le hx hy hy' ht)
      (Nat.cast_nonneg _)
  exact hb.trans (by linarith only [projection_compression_distance hr hr' hy])

theorem projection_mul_sq_le {Q : ComplexMatrix d} (hy : star y = y) (hy' : y * y = y)
    (hq : Q * y = y) (X : ComplexMatrix d) :
    ‖matrixVector (X * y)‖ ^ 2 ≤ ‖matrixVector (X * Q)‖ ^ 2 := by
  simpa only [mul_assoc, hq] using
    matrixVector_contraction_right hy (projection_contraction hy hy') (X * Q)

end

end B0191
