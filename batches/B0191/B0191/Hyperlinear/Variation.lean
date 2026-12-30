module

public import B0191.Hyperlinear.ResolventDifferences
public import B0191.Hyperlinear.ResolventCommutators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A p : ComplexMatrix d}

def boundaryForm (p X : ComplexMatrix d) : ℝ :=
  ‖matrixVector (p * X)‖ ^ 2 + ‖matrixVector (X * p)‖ ^ 2

theorem boundaryForm_eq (hp : star p = p) (hi : p * p = p) (X : ComplexMatrix d) :
    boundaryForm p X = traceForm X (p * X + X * p) := by
  rw [boundaryForm, ← traceForm_self, ← traceForm_self, traceForm_add,
    ← traceForm_left hp X (p * X), ← traceForm_right hp X (X * p),
    ← mul_assoc, mul_assoc X p p, hi]

theorem boundaryForm_sub (hp : star p = p) (hi : p * p = p)
    (X Z : ComplexMatrix d) (hz : p * Z + Z * p = Z) :
    boundaryForm p (X - Z) =
      boundaryForm p X + ‖matrixVector Z‖ ^ 2 - 2 * traceForm X Z := by
  have he : traceForm Z (p * X + X * p) = traceForm X Z := by
    rw [traceForm_add, traceForm_left hp, traceForm_right hp, traceForm_comm (p * Z),
      traceForm_comm (Z * p), ← traceForm_add, hz]
  rw [boundaryForm_eq hp hi, boundaryForm_eq hp hi, mul_sub, sub_mul, sub_add_sub_comm, hz,
    traceForm_sub, traceForm_comm (X - Z), traceForm_sub, traceForm_comm _ X,
    traceForm_comm _ Z, he, traceForm_comm (X - Z), traceForm_sub, traceForm_comm Z X,
    traceForm_self]
  ring

theorem variation_bound (ha : A.PosSemidef) (hp : star p = p) (hi : p * p = p)
    {c : ℝ} (hc : 0 ≤ c) (u : ComplexMatrix d) :
    let X := resolventCommutator A u
    let Y := resolventCommutator (A + c • p) u
    let Z := u * p - p * u
    commutatorForm (A + c • p) u +
        (‖matrixVector (X - Y)‖ ^ 2 + c * boundaryForm p (Y - Z)) ≤
      commutatorForm A u + c * ‖matrixVector Z‖ ^ 2 := by
  let X := resolventCommutator A u
  let Y := resolventCommutator (A + c • p) u
  let Z := u * p - p * u
  have hz : p * Z + Z * p = Z := by
    unfold Z
    rw [mul_sub, sub_mul, ← mul_assoc p p u, hi, mul_assoc u p p, hi, mul_assoc p u p]
    abel
  have hb := ha.add ((projection_posSemidef hp hi).smul hc)
  have he := traceForm_difference ha X Y
  dsimp only at he
  rw [show (1 + A) * X * (1 + A) = _ from resolventCommutator_eq ha u] at he
  have ht := traceForm_increment ha hp hi hc Y
  dsimp only at ht
  rw [add_assoc, show (1 + (A + c • p)) * Y * (1 + (A + c • p)) =
    u * (A + c • p) - (A + c • p) * u from resolventCommutator_eq hb u] at ht
  have hh : commutatorForm (A + c • p) u = traceForm Y (u * A - A * u) + c * traceForm Y Z := by
    change traceForm Y _ = _
    unfold Z
    rw [mul_add, add_mul, add_sub_add_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      traceForm_add, traceForm_smul]
  change _ ≤ commutatorForm (A + c • p) u at ht
  change _ ≤ commutatorForm A u + _ at he
  change commutatorForm (A + c • p) u +
    (‖matrixVector (X - Y)‖ ^ 2 + c * boundaryForm p (Y - Z)) ≤
      commutatorForm A u + c * ‖matrixVector Z‖ ^ 2
  rw [boundaryForm_sub hp hi Y Z hz, boundaryForm]
  linarith only [he, ht, hh]

theorem right_boundary_bound (hp : star p = p) (hi : p * p = p) {c : ℝ} (hc : 0 ≤ c)
    (X Y Z : ComplexMatrix d) :
    c / (2 + c) * ‖matrixVector (X * p)‖ ^ 2 ≤
      ‖matrixVector (X - Y)‖ ^ 2 + c * boundaryForm p (Y - Z) + c * ‖matrixVector Z‖ ^ 2 := by
  let a := ‖matrixVector (X - Y)‖
  let b := ‖matrixVector ((Y - Z) * p)‖
  let e := ‖matrixVector Z‖
  have hh : ‖matrixVector (X * p)‖ ≤ a + b + e := by
    have h : X * p = (X - Y) * p + (Y - Z) * p + Z * p := by simp only [sub_mul]; abel
    rw [h, matrixVector_add, matrixVector_add]
    have hm := matrixVector_mul_le_right hp (projection_contraction hp hi)
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hm _) le_rfl)) (hm _))
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h₂ : b ^ 2 ≤ boundaryForm p (Y - Z) := le_add_of_nonneg_left (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hc)
    (show 0 ≤ 2 + c by positivity)
  change _ ≤ (a ^ 2 + c * boundaryForm p (Y - Z) + c * e ^ 2) * (2 + c)
  linarith only [h₁, h₃, sq_nonneg (a - c * b), sq_nonneg (a - c * e),
    mul_nonneg hc (sq_nonneg (b - e))]

end

end B0191
