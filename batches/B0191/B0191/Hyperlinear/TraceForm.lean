module

public import B0191.Hyperlinear.ProjectionCoverage

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder MatrixOrder
open Matrix

variable {d : ℕ}

theorem normalizedTrace_mul_nonneg {A B : ComplexMatrix d} (ha : A.PosSemidef)
    (hb : B.PosSemidef) : 0 ≤ normalizedTrace (A * B) := by
  let C := CFC.sqrt B
  have he : star C = C := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hh : C * C = B := by rw [← sq]; exact CFC.sq_sqrt B hb.nonneg
  have ht := normalizedTrace_nonneg (ha.conjTranspose_mul_mul_same C)
  rw [← Matrix.star_eq_conjTranspose, he, mul_assoc, normalizedTrace_mul_comm, mul_assoc,
    hh] at ht
  exact ht

def traceForm (X Y : ComplexMatrix d) : ℝ := normalizedTrace (star X * Y)

theorem traceForm_self (X : ComplexMatrix d) : traceForm X X = ‖matrixVector X‖ ^ 2 :=
  normalizedTrace_star_mul X

theorem traceForm_comm (X Y : ComplexMatrix d) : traceForm X Y = traceForm Y X := by
  have hh (A : ComplexMatrix d) : normalizedTrace (star A) = normalizedTrace A := by
    simp [normalizedTrace, Matrix.star_eq_conjTranspose]
  rw [traceForm, traceForm, ← hh, star_mul, star_star]

theorem traceForm_add (X Y Z : ComplexMatrix d) :
    traceForm X (Y + Z) = traceForm X Y + traceForm X Z := by
  simp only [traceForm, mul_add, normalizedTrace_add]

theorem traceForm_sub (X Y Z : ComplexMatrix d) :
    traceForm X (Y - Z) = traceForm X Y - traceForm X Z := by
  simp only [traceForm, mul_sub, normalizedTrace_sub]

theorem traceForm_smul (t : ℝ) (X Y : ComplexMatrix d) :
    traceForm X (t • Y) = t * traceForm X Y := by
  rw [traceForm, traceForm, mul_smul_comm, normalizedTrace, normalizedTrace, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, mul_div_assoc]

theorem traceForm_left {A : ComplexMatrix d} (ha : star A = A) (X Y : ComplexMatrix d) :
    traceForm X (A * Y) = traceForm (A * X) Y := by
  rw [traceForm, traceForm, star_mul, ha, mul_assoc]

theorem traceForm_right {A : ComplexMatrix d} (ha : star A = A) (X Y : ComplexMatrix d) :
    traceForm X (Y * A) = traceForm (X * A) Y := by
  rw [traceForm, traceForm, star_mul, ha, ← mul_assoc, normalizedTrace_mul_comm _ A, mul_assoc]

theorem traceForm_mul_nonneg {A B : ComplexMatrix d} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (X : ComplexMatrix d) : 0 ≤ traceForm X (A * X * B) := by
  unfold traceForm
  rw [← mul_assoc, ← mul_assoc]
  exact normalizedTrace_mul_nonneg (ha.conjTranspose_mul_mul_same X) hb

theorem traceForm_variational {A : ComplexMatrix d} (ha : A.PosSemidef)
    (X Y : ComplexMatrix d) :
    2 * traceForm Y (A * X * A) ≤ traceForm X (A * X * A) + traceForm Y (A * Y * A) := by
  have he : traceForm X (A * Y * A) = traceForm Y (A * X * A) := by
    have hs : star A = A := ha.isHermitian
    rw [traceForm_right hs, traceForm_left hs, ← mul_assoc, traceForm_comm]
  have h := traceForm_mul_nonneg ha ha (X - Y)
  rw [mul_sub, sub_mul, traceForm_sub, traceForm_comm (X - Y),
    traceForm_comm (X - Y), traceForm_sub, traceForm_sub,
    traceForm_comm _ X, traceForm_comm _ Y, traceForm_comm (A * Y * A) X,
    traceForm_comm (A * Y * A) Y, he] at h
  linarith

end

end B0191
