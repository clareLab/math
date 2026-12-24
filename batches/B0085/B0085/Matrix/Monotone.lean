module

public import B0085.Matrix.Support
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

@[expose] public section

namespace B0085

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  rw [← cfc_sqrt_mul_self hA, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h := hB.mul_mul_conjTranspose_same (hA.1.cfc Real.sqrt)
  rw [conjTranspose_cfc, Matrix.mul_assoc] at h
  exact h.trace_nonneg

theorem re_trace_nonneg_of_mul {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  simpa using (Complex.le_def.mp (trace_mul_nonneg hA hB)).1

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem posSemidef_cfc_sqrt_sub {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B - A).PosSemidef) : (hB.1.cfc Real.sqrt - hA.1.cfc Real.sqrt).PosSemidef := by
  have h1 : CFC.sqrt A ≤ CFC.sqrt B := CFC.sqrt_le_sqrt A B h
  rw [CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA),
    CFC.sqrt_eq_real_sqrt B (Matrix.nonneg_iff_posSemidef.mpr hB), cfcₙ_eq_cfc, cfcₙ_eq_cfc,
    hA.1.cfc_eq, hB.1.cfc_eq] at h1
  exact h1

end B0085
