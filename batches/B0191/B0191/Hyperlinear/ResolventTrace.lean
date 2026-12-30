module

public import B0191.Hyperlinear.Resolvent

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder
open Matrix

variable {d : ℕ} {A f : ComplexMatrix d}

def normalizedTrace (x : ComplexMatrix d) : ℝ := x.trace.re / d

theorem normalizedTrace_nonneg {x : ComplexMatrix d} (hx : x.PosSemidef) :
    0 ≤ normalizedTrace x :=
  div_nonneg (Complex.nonneg_iff.mp hx.trace_nonneg).1 (Nat.cast_nonneg _)

theorem normalizedTrace_add (x y : ComplexMatrix d) :
    normalizedTrace (x + y) = normalizedTrace x + normalizedTrace y := by
  simp [normalizedTrace, add_div]

theorem normalizedTrace_sub (x y : ComplexMatrix d) :
    normalizedTrace (x - y) = normalizedTrace x - normalizedTrace y := by
  simp [normalizedTrace, sub_div]

theorem normalizedTrace_star_mul (x : ComplexMatrix d) :
    normalizedTrace (star x * x) = ‖matrixVector x‖ ^ 2 := by
  rw [matrixVector_sq_eq, Spectral.hilbertSchmidtSq_eq_trace]
  rfl

theorem normalizedTrace_one (hd : 0 < d) : normalizedTrace (1 : ComplexMatrix d) = 1 :=
  (matrixVector_projection_sq (p := (1 : ComplexMatrix d)) (star_one _) (one_mul _)).symm.trans
    (by rw [show ‖matrixVector (1 : ComplexMatrix d)‖ = 1 from matrixVector_unitary_norm hd 1,
      one_pow])

theorem projection_posSemidef (hf : star f = f) (hf' : f * f = f) : f.PosSemidef := by
  have hh : (star f * f).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self f
  rwa [hf, hf'] at hh

theorem resolvent_trace_decrease (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f) :
    ‖matrixVector (resolvent A * f)‖ ^ 2 ≤
      2 * (normalizedTrace (resolvent A) - normalizedTrace (resolvent (A + f))) := by
  have hb := projection_posSemidef hf hf'
  let R := resolvent A
  let D := resolvent (A + f)
  let X := R - D
  have he : normalizedTrace (star D * f * D) = ‖matrixVector (D * f)‖ ^ 2 := by
    rw [← normalizedTrace_star_mul, star_mul, hf]
    unfold normalizedTrace
    have hd : star D = D := (resolvent_posDef (ha.add hb)).isHermitian
    rw [hd, ← mul_assoc, Matrix.trace_mul_comm (f * D * D) f, ← mul_assoc, ← mul_assoc, hf',
      Matrix.trace_mul_comm (D * f) D, ← mul_assoc D D f, Matrix.trace_mul_comm (D * D) f,
      ← mul_assoc]
  have h₁ : ‖matrixVector (X * f)‖ ^ 2 ≤ ‖matrixVector X‖ ^ 2 := by
    have hu : IsOrthogonalFamily (fun _ : Unit => f) :=
      ⟨fun _ => hf, fun _ => hf', fun i j h => (h (Subsingleton.elim i j)).elim⟩
    simpa using hu.sum_norm_sq X
  have h₂ : ‖matrixVector X‖ ^ 2 + ‖matrixVector (D * f)‖ ^ 2 ≤ normalizedTrace X := by
    have hi : X = star X * X + star X * A * X + star D * f * D := resolvent_sub ha hb
    conv_rhs => rw [hi, normalizedTrace_add, normalizedTrace_add, he, normalizedTrace_star_mul]
    exact add_le_add_left (le_add_of_nonneg_right
      (normalizedTrace_nonneg (ha.conjTranspose_mul_mul_same X))) _
  have hx : R * f = X * f + D * f := by rw [← add_mul, sub_add_cancel]
  have ht := norm_add_le (matrixVector (X * f)) (matrixVector (D * f))
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [← normalizedTrace_sub, hx, matrixVector_add]
  change _ ≤ 2 * normalizedTrace X
  linarith only [hs, h₁, h₂, sq_nonneg (‖matrixVector (X * f)‖ - ‖matrixVector (D * f)‖)]

end

end B0191
