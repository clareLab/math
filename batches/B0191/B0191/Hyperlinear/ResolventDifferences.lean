module

public import B0191.Hyperlinear.CommutatorVariation

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d}

theorem traceForm_coercive (ha : A.PosSemidef) (X : ComplexMatrix d) :
    ‖matrixVector X‖ ^ 2 ≤ traceForm X ((1 + A) * X * (1 + A)) := by
  have hh : (1 + A).PosSemidef := Matrix.PosSemidef.one.add ha
  have he := traceForm_mul_nonneg Matrix.PosSemidef.one ha X
  rw [one_mul] at he
  rw [add_mul, one_mul, add_mul, traceForm_add, mul_add X, mul_one, traceForm_add,
    traceForm_self]
  exact (le_add_of_nonneg_right he).trans
    (le_add_of_nonneg_right (traceForm_mul_nonneg ha hh _))

theorem traceForm_difference (ha : A.PosSemidef) (X Y : ComplexMatrix d) :
    let B := 1 + A
    2 * traceForm Y (B * X * B) + ‖matrixVector (X - Y)‖ ^ 2 ≤
      traceForm X (B * X * B) + traceForm Y (B * Y * B) := by
  let B := 1 + A
  have he : traceForm X (B * Y * B) = traceForm Y (B * X * B) := by
    have hs : star B = B := (Matrix.PosSemidef.one.add ha).isHermitian
    rw [traceForm_right hs, traceForm_left hs, ← mul_assoc, traceForm_comm]
  have h : ‖matrixVector (X - Y)‖ ^ 2 ≤ traceForm (X - Y) (B * (X - Y) * B) :=
    traceForm_coercive ha _
  rw [mul_sub, sub_mul, traceForm_sub, traceForm_comm (X - Y),
    traceForm_comm (X - Y), traceForm_sub, traceForm_sub,
    traceForm_comm _ X, traceForm_comm _ Y, traceForm_comm (B * Y * B) X,
    traceForm_comm (B * Y * B) Y, he] at h
  change 2 * traceForm Y (B * X * B) + _ ≤ traceForm X (B * X * B) + traceForm Y (B * Y * B)
  linarith

theorem commutatorForm_difference (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 0 ≤ c) (u : ComplexMatrix d) :
    let D := resolvent A - resolvent (A + c • f)
    commutatorForm (A + c • f) u + ‖matrixVector (u * D - D * u)‖ ^ 2 ≤
      commutatorForm A u + 2 * c * ‖matrixVector (u * f - f * u)‖ ^ 2 := by
  let Y := resolventCommutator (A + c • f) u
  let X := resolventCommutator A u
  let Z := u * f - f * u
  have hb := ha.add ((projection_posSemidef hf hf').smul hc)
  have he := traceForm_difference ha X Y
  dsimp only at he
  rw [show (1 + A) * X * (1 + A) = _ from resolventCommutator_eq ha u] at he
  have hi := traceForm_increment ha hf hf' hc Y
  dsimp only at hi
  rw [add_assoc, show (1 + (A + c • f)) * Y * (1 + (A + c • f)) =
    u * (A + c • f) - (A + c • f) * u from resolventCommutator_eq hb u] at hi
  have hh : commutatorForm (A + c • f) u = traceForm Y (u * A - A * u) + c * traceForm Y Z := by
    change traceForm Y _ = _
    unfold Z
    rw [mul_add, add_mul, add_sub_add_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      traceForm_add, traceForm_smul]
  have ht : 2 * traceForm Y Z ≤ ‖matrixVector (f * Y)‖ ^ 2 +
      ‖matrixVector (Y * f)‖ ^ 2 + 2 * ‖matrixVector Z‖ ^ 2 := by
    have hz : Z = f * Z + Z * f := by
      unfold Z
      rw [mul_sub, sub_mul, ← mul_assoc f f u, hf', mul_assoc u f f, hf', mul_assoc f u f]
      abel
    have hZ : traceForm Y Z = traceForm (f * Y) Z + traceForm (Y * f) Z := by
      rw [← traceForm_left hf, ← traceForm_right hf, ← traceForm_add, ← hz]
    have hy (V : ComplexMatrix d) :
        2 * traceForm V Z ≤ ‖matrixVector V‖ ^ 2 + ‖matrixVector Z‖ ^ 2 := by
      have hh := traceForm_mul_nonneg Matrix.PosSemidef.one Matrix.PosSemidef.one (V - Z)
      rw [one_mul, mul_one, traceForm_sub, traceForm_comm (V - Z), traceForm_sub,
        traceForm_comm (V - Z), traceForm_sub Z V Z, traceForm_comm Z V, traceForm_self,
        traceForm_self] at hh
      linarith
    linarith only [hZ, hy (f * Y), hy (Y * f)]
  change _ ≤ commutatorForm (A + c • f) u at hi
  change _ ≤ commutatorForm A u + _ at he
  let D := resolvent A - resolvent (A + c • f)
  have hd : u * D - D * u = Y - X := by
    unfold D X Y resolventCommutator
    rw [mul_sub, sub_mul]
    abel
  change commutatorForm (A + c • f) u + ‖matrixVector (u * D - D * u)‖ ^ 2 ≤
    commutatorForm A u + 2 * c * ‖matrixVector Z‖ ^ 2
  rw [hd, matrixVector_sub, norm_sub_rev, ← matrixVector_sub]
  linarith only [he, hi, hh, mul_le_mul_of_nonneg_left ht hc]

end

end B0191
