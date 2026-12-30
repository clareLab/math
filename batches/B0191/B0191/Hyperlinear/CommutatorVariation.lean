module

public import B0191.Hyperlinear.TraceIncrement

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d}

def resolventCommutator (A u : ComplexMatrix d) : ComplexMatrix d :=
  resolvent A * u - u * resolvent A

def commutatorForm (A u : ComplexMatrix d) : ℝ :=
  traceForm (resolventCommutator A u) (u * A - A * u)

theorem resolventCommutator_eq (ha : A.PosSemidef) (u : ComplexMatrix d) :
    (1 + A) * resolventCommutator A u * (1 + A) = u * A - A * u := by
  rw [resolventCommutator, mul_sub, ← mul_assoc, mul_resolvent ha, one_mul, sub_mul,
    ← mul_assoc (1 + A) u, mul_assoc ((1 + A) * u), resolvent_mul ha, mul_one, mul_add,
    mul_one, add_mul, one_mul, add_sub_add_left_eq_sub]

theorem commutatorForm_nonneg (ha : A.PosSemidef) (u : ComplexMatrix d) :
    0 ≤ commutatorForm A u := by
  have hh := Matrix.PosSemidef.one.add ha
  rw [commutatorForm, ← resolventCommutator_eq ha]
  exact traceForm_mul_nonneg hh hh _

theorem commutatorForm_step (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 0 ≤ c) (u : ComplexMatrix d) :
    commutatorForm (A + c • f) u +
        c / 2 * ‖matrixVector (resolventCommutator (A + c • f) u * f)‖ ^ 2 ≤
      commutatorForm A u + 4 * c * ‖matrixVector (u * f - f * u)‖ ^ 2 := by
  let Y := resolventCommutator (A + c • f) u
  have hb := ha.add ((projection_posSemidef hf hf').smul hc)
  have he := traceForm_variational (Matrix.PosSemidef.one.add ha) (resolventCommutator A u) Y
  rw [resolventCommutator_eq ha] at he
  have hi := traceForm_increment ha hf hf' hc Y
  dsimp only at hi
  rw [add_assoc, show (1 + (A + c • f)) * Y * (1 + (A + c • f)) =
    u * (A + c • f) - (A + c • f) * u from resolventCommutator_eq hb u] at hi
  have hh : commutatorForm (A + c • f) u =
      traceForm Y (u * A - A * u) + c * traceForm Y (u * f - f * u) := by
    change traceForm Y _ = _
    rw [mul_add, add_mul, add_sub_add_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      traceForm_add, traceForm_smul]
  change _ ≤ commutatorForm (A + c • f) u at hi
  change _ ≤ commutatorForm A u + _ at he
  change commutatorForm (A + c • f) u + c / 2 * ‖matrixVector (Y * f)‖ ^ 2 ≤ _
  linarith only [he, hi, hh, mul_le_mul_of_nonneg_left (traceForm_commutator_bound hf hf' u Y) hc,
    mul_nonneg hc (sq_nonneg ‖matrixVector (f * Y)‖)]

end

end B0191
