module

public import B0191.Hyperlinear.CornerIsometry

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {d m : ℕ} {p : ComplexMatrix d} {V : Matrix (Fin d) (Fin m) ℂ}

theorem matrixVector_sub_sq (X Y : ComplexMatrix d) :
    ‖matrixVector (X - Y)‖ ^ 2 =
      ‖matrixVector X‖ ^ 2 + ‖matrixVector Y‖ ^ 2 - 2 * traceForm X Y := by
  rw [← traceForm_self, traceForm_sub, traceForm_comm (X - Y), traceForm_sub,
    traceForm_comm (X - Y), traceForm_sub, traceForm_self, traceForm_self, traceForm_comm Y X]
  ring

theorem matrixVector_mean_distance {X Y Z : ComplexMatrix d}
    (hp : star p = p) (hp' : p * p = p)
    (hy : star Y * Y = star X * X) (hz : star Z * Z = star X * X)
    (he : Y + Z = (2 : ℝ) • (p * X)) :
    ‖matrixVector (X - Y)‖ ^ 2 + ‖matrixVector (X - Z)‖ ^ 2 =
      4 * ‖matrixVector (X - p * X)‖ ^ 2 := by
  have hh := congrArg (traceForm X) he
  rw [traceForm_add, traceForm_smul] at hh
  have ht : ‖matrixVector (p * X)‖ ^ 2 = traceForm X (p * X) := by
    rw [← traceForm_self, ← traceForm_left hp X (p * X), ← mul_assoc, hp']
  rw [matrixVector_sub_sq, matrixVector_sub_sq, matrixVector_sub_sq, ht,
    ← normalizedTrace_star_mul Y, ← normalizedTrace_star_mul Z, hy, hz,
    normalizedTrace_star_mul]
  linarith only [hh]

theorem cornerMatrix_distance (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p)
    (hh : star p = p) (hi : p * p = p) {U : UnitaryMatrix d} {v : Bool → UnitaryMatrix m}
    (he : (1 / 2 : ℂ) • ((v true).val + (v false).val) = Vᴴ * U.val * V)
    (b : Bool) :
    ‖matrixVector (U.val * p - cornerMatrix V (v b).val)‖ ^ 2 ≤
      4 * ‖matrixVector (U.val * p - p * U.val)‖ ^ 2 := by
  have hu : star (U.val * p) * (U.val * p) = p := by
    rw [star_mul, hh, mul_assoc, ← mul_assoc (star U.val), U.property.1, one_mul, hi]
  have hw (j) := (cornerMatrix_unitary hv hp (v j)).1.trans hu.symm
  have ha := cornerMatrix_mean hp he
  rw [mul_assoc p] at ha
  have ht := matrixVector_mean_distance hh hi (hw true) (hw false) ha
  have hl := matrixVector_contraction_right hh (projection_contraction hh hi)
    (U.val * p - p * U.val)
  rw [sub_mul, mul_assoc U.val, hi, mul_assoc p] at hl
  have hb := ht.le.trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4))
  cases b
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb

end

end B0191
