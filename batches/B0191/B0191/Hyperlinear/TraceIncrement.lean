module

public import B0191.Hyperlinear.TraceForm

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d}

theorem traceForm_bound (X Y : ComplexMatrix d) :
    2 * traceForm X Y ≤ ‖matrixVector X‖ ^ 2 / 2 + 2 * ‖matrixVector Y‖ ^ 2 := by
  rw [traceForm_comm]
  linarith only [normalizedTrace_mul_le Y X, show traceForm Y X =
    normalizedTrace (star Y * X) from rfl]

theorem traceForm_commutator_bound (hf : star f = f) (hf' : f * f = f)
    (u X : ComplexMatrix d) :
    2 * traceForm X (u * f - f * u) ≤
      (‖matrixVector (f * X)‖ ^ 2 + ‖matrixVector (X * f)‖ ^ 2) / 2 +
        4 * ‖matrixVector (u * f - f * u)‖ ^ 2 := by
  let Z := u * f - f * u
  have he : Z = f * Z + Z * f := by
    unfold Z
    rw [mul_sub, sub_mul, ← mul_assoc f f u, hf', mul_assoc u f f, hf', mul_assoc f u f]
    abel
  have hh : traceForm X Z = traceForm (f * X) Z + traceForm (X * f) Z := by
    rw [← traceForm_left hf, ← traceForm_right hf, ← traceForm_add, ← he]
  change 2 * traceForm X Z ≤ _ + 4 * ‖matrixVector Z‖ ^ 2
  linarith only [hh, traceForm_bound (f * X) Z, traceForm_bound (X * f) Z]

theorem traceForm_increment (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 0 ≤ c) (X : ComplexMatrix d) :
    let B := 1 + A
    traceForm X (B * X * B) +
        c * (‖matrixVector (f * X)‖ ^ 2 + ‖matrixVector (X * f)‖ ^ 2) ≤
      traceForm X ((B + c • f) * X * (B + c • f)) := by
  let B := 1 + A
  have hfp := projection_posSemidef hf hf'
  have hl : ‖matrixVector (f * X)‖ ^ 2 ≤ traceForm X (f * X * B) := by
    have he : traceForm X (f * X) = ‖matrixVector (f * X)‖ ^ 2 := by
      rw [← traceForm_self, ← traceForm_left hf X (f * X), ← mul_assoc, hf']
    unfold B
    rw [mul_add, mul_one, traceForm_add, he]
    exact le_add_of_nonneg_right (traceForm_mul_nonneg hfp ha _)
  have hr : ‖matrixVector (X * f)‖ ^ 2 ≤ traceForm X (B * X * f) := by
    have he : traceForm X (X * f) = ‖matrixVector (X * f)‖ ^ 2 := by
      rw [← traceForm_self, ← traceForm_right hf X (X * f), mul_assoc, hf']
    unfold B
    rw [add_mul, one_mul, add_mul, traceForm_add, he]
    exact le_add_of_nonneg_right (traceForm_mul_nonneg ha hfp _)
  have he : (B + c • f) * X * (B + c • f) =
      B * X * B + c • (f * X * B + B * X * f) + (c * c) • (f * X * f) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    abel
  change _ ≤ traceForm X ((B + c • f) * X * (B + c • f))
  rw [he, traceForm_add, traceForm_add, traceForm_smul, traceForm_smul, traceForm_add]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hl hr) hc) _).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg c) (traceForm_mul_nonneg hfp hfp _)))

end

end B0191
