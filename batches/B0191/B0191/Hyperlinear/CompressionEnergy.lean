module

public import B0191.Hyperlinear.ResolventEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ}

theorem energy_sub_le (S : Finset G) (U : G → UnitaryMatrix d) (x y : ComplexMatrix d) :
    commutatorEnergy S U y ≤ 2 * commutatorEnergy S U x + 2 * ‖matrixVector (y - x)‖ ^ 2 := by
  by_cases hs : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    let D (a : G) (z : ComplexMatrix d) := (U a).val * z - z * (U a).val
    have hu (a : G) (_ : a ∈ S) :
        ‖matrixVector (D a y)‖ ^ 2 ≤ 2 * ‖matrixVector (D a x)‖ ^ 2 +
          8 * ‖matrixVector (y - x)‖ ^ 2 := by
      have he : D a y = D a x + D a (y - x) := by
        unfold D
        rw [mul_sub, sub_mul]
        abel
      rw [he]
      refine (matrixVector_add_sq_le _ _).trans (add_le_add_right ?_ _)
      have ht := norm_sub_le (matrixVector ((U a).val * (y - x)))
        (matrixVector ((y - x) * (U a).val))
      rw [matrixVector_mul_left_norm, matrixVector_mul_right_norm, ← matrixVector_sub] at ht
      unfold D
      linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2]
    have h := Finset.sum_le_sum (s := S) hu
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    change (∑ a ∈ S, ‖matrixVector (D a y)‖ ^ 2) / (4 * S.card) ≤
      2 * ((∑ a ∈ S, ‖matrixVector (D a x)‖ ^ 2) / (4 * S.card)) + _
    field_simp
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [commutatorEnergy]

theorem matrixVector_contraction_right {R : ComplexMatrix d} (hr : star R = R)
    (hR : Spectral.IsContraction R) (x : ComplexMatrix d) :
    ‖matrixVector (x * R)‖ ^ 2 ≤ ‖matrixVector x‖ ^ 2 := by
  rw [← matrixVector_star_norm, star_mul, hr]
  exact (matrixVector_contraction hR _).trans_eq (by rw [matrixVector_star_norm])

theorem projection_contraction {r : ComplexMatrix d} (hr : star r = r) (hr' : r * r = r) :
    Spectral.IsContraction r := by
  apply Spectral.isContraction_of_isIdempotentElem
  · simp only [← Matrix.star_eq_conjTranspose, hr, hr']
  · rw [← Matrix.star_eq_conjTranspose, hr, hr']
    exact hr'

theorem compression_distance {r R : ComplexMatrix d}
    (hr : star r = r) (hr' : r * r = r) (hs : star R = R) (hc : Spectral.IsContraction R) :
    ‖matrixVector (R - r * R * r)‖ ^ 2 ≤ 4 * ‖matrixVector (1 - r)‖ ^ 2 := by
  rw [
    show R - r * R * r = (1 - r) * R + r * (R * (1 - r)) by
      rw [sub_mul, one_mul, mul_sub, mul_one, mul_sub, ← mul_assoc]; abel]
  linarith only [matrixVector_add_sq_le ((1 - r) * R) (r * (R * (1 - r))),
    matrixVector_contraction_right hs hc (1 - r),
    matrixVector_contraction (projection_contraction hr hr') (R * (1 - r)),
    matrixVector_contraction hc (1 - r)]

theorem compression_energy (S : Finset G) (U : G → UnitaryMatrix d) {r R : ComplexMatrix d}
    (hr : star r = r) (hr' : r * r = r) (hs : star R = R) (hc : Spectral.IsContraction R) :
    commutatorEnergy S U (r * R * r) ≤
      2 * commutatorEnergy S U R + 8 * ‖matrixVector (1 - r)‖ ^ 2 := by
  refine (energy_sub_le S U R _).trans (add_le_add_right ?_ _)
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub]
  linarith only [compression_distance hr hr' hs hc]

end

end B0191
