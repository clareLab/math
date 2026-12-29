module

public import B0189.Incidence.OrthogonalPair

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.UnitColumn

open Matrix
open scoped Kronecker ComplexOrder

def normalize (v : Column) (r : ℝ) (hr : 0 < r) (hv : vᴴ * v = (r : ℂ) • 1) : UnitColumn where
  vector := (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • v
  norm := by
    have e : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr.le, Complex.ofReal_inv]
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, e, hv, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr.ne'),
      one_smul]

theorem normalize_projection (v : Column) (r : ℝ) (hr : 0 < r) (hv : vᴴ * v = (r : ℂ) • 1) :
    (normalize v r hr hv).projection.val = amplification ((r : ℂ)⁻¹ • (v * vᴴ)) := by
  have e : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr.le, Complex.ofReal_inv]
  simp only [projection, normalize, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, e]

variable (x y : UnitColumn) (h : x.vectorᴴ * y.vector = 0)

include h in
theorem sum_norm : (x.vector + y.vector)ᴴ * (x.vector + y.vector) = ((2 : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, x.norm, y.norm,
    h, x.symmetry y h, zero_add, add_zero, Complex.ofReal_ofNat, two_smul]

include h in
theorem difference_norm :
    (x.vector - y.vector)ᴴ * (x.vector - y.vector) = ((2 : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, x.norm, y.norm,
    h, x.symmetry y h, zero_sub, sub_zero, sub_neg_eq_add, Complex.ofReal_ofNat, two_smul]

def plus (h : x.vectorᴴ * y.vector = 0) : UnitColumn :=
  normalize (x.vector + y.vector) 2 (by norm_num) (x.sum_norm y h)

def minus (h : x.vectorᴴ * y.vector = 0) : UnitColumn :=
  normalize (x.vector - y.vector) 2 (by norm_num) (x.difference_norm y h)

theorem minus_eq : (x.minus y h).projection.val = ((x.square y h).cell 1 1).val := by
  rw [minus, normalize_projection, x.middle y h, Complex.ofReal_ofNat, one_div]

theorem plus_minus : (x.plus y h).vectorᴴ * (x.minus y h).vector = 0 := by
  simp only [plus, minus, normalize, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, x.norm, y.norm,
    h, x.symmetry y h, sub_zero, zero_sub, add_neg_cancel, smul_zero, smul_zero]

theorem split : (x.plus y h).projection.val + (x.minus y h).projection.val =
    (x.square y h).support.val := by
  rw [← x.sum y h, plus, minus, normalize_projection, normalize_projection, Complex.ofReal_ofNat]
  have e : (2 : ℂ)⁻¹ • ((x.vector + y.vector) * (x.vector + y.vector)ᴴ) +
      (2 : ℂ)⁻¹ • ((x.vector - y.vector) * (x.vector - y.vector)ᴴ) =
      x.vector * x.vectorᴴ + y.vector * y.vectorᴴ := by
    rw [← smul_add, conjTranspose_add, conjTranspose_sub]
    have he : (x.vector + y.vector) * (x.vectorᴴ + y.vectorᴴ) +
        (x.vector - y.vector) * (x.vectorᴴ - y.vectorᴴ) =
        (2 : ℂ) • (x.vector * x.vectorᴴ + y.vector * y.vectorᴴ) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, two_smul]
      abel
    rw [he, inv_smul_smul₀ two_ne_zero]
  have ha (A B : Matrix (Fin 3) (Fin 3) ℂ) :
      amplification A + amplification B = amplification (A + B) := by
    rw [amplification, amplification, amplification, add_kronecker]
    rfl
  rw [ha, e, ← ha]
  rfl

end B0189.Incidence.MeasurementRow.UnitColumn

end
