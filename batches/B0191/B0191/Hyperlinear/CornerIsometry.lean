module

public import B0191.Hyperlinear.CornerCommutation

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {d m : ℕ} {p : ComplexMatrix d} {V : Matrix (Fin d) (Fin m) ℂ}

def cornerMatrix (V : Matrix (Fin d) (Fin m) ℂ) (X : ComplexMatrix m) : ComplexMatrix d :=
  V * X * Vᴴ

theorem cornerMatrix_mul (hv : Vᴴ * V = 1) (X Y : ComplexMatrix m) :
    cornerMatrix V (X * Y) = cornerMatrix V X * cornerMatrix V Y := by
  simp only [cornerMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]

theorem cornerMatrix_sub (V : Matrix (Fin d) (Fin m) ℂ) (X Y : ComplexMatrix m) :
    cornerMatrix V (X - Y) = cornerMatrix V X - cornerMatrix V Y := by
  rw [cornerMatrix, Matrix.mul_sub, Matrix.sub_mul]
  rfl

theorem cornerMatrix_one (hp : V * Vᴴ = p) : cornerMatrix V 1 = p := by
  rw [cornerMatrix, Matrix.mul_one, hp]

theorem cornerMatrix_star (V : Matrix (Fin d) (Fin m) ℂ) (X : ComplexMatrix m) :
    star (cornerMatrix V X) = cornerMatrix V (star X) := by
  simp [cornerMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem cornerMatrix_unitary (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p) (u : UnitaryMatrix m) :
    star (cornerMatrix V u.val) * cornerMatrix V u.val = p ∧
      cornerMatrix V u.val * star (cornerMatrix V u.val) = p := by
  rw [cornerMatrix_star, ← cornerMatrix_mul hv, ← cornerMatrix_mul hv, u.property.1,
    u.property.2, cornerMatrix_one hp]
  exact ⟨rfl, rfl⟩

theorem cornerMatrix_trace (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p) :
    normalizedTrace p = (m : ℝ) / d := by
  rw [normalizedTrace, ← hp, Matrix.trace_mul_comm, hv, trace_one]
  simp

theorem cornerMatrix_sq (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p) (hd : 0 < d)
    (X : ComplexMatrix m) : cornerSq p (cornerMatrix V X) = ‖matrixVector X‖ ^ 2 := by
  rw [cornerSq, matrixVector_sq_eq, cornerMatrix,
    Spectral.hilbertSchmidtSq_mul_isometry_conjTranspose hv,
    Spectral.hilbertSchmidtSq_isometry_mul hv, cornerMatrix_trace hv hp,
    div_div_div_cancel_right₀ (by exact_mod_cast hd.ne'), matrixVector_sq_eq]

theorem cornerMatrix_contraction (hv : Vᴴ * V = 1) (u : UnitaryMatrix m) :
    Spectral.IsContraction (cornerMatrix V u.val) :=
  ((Spectral.isContraction_of_conjTranspose_mul_self_eq_one hv).mul
    (Spectral.isContraction_of_mem_unitaryGroup u.property)).mul
      (Spectral.isContraction_conjTranspose_of_conjTranspose_mul_self_eq_one hv)

theorem cornerMatrix_mul_right (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p)
    (u : UnitaryMatrix m) : p * cornerMatrix V u.val = cornerMatrix V u.val := by
  rw [← cornerMatrix_one hp, ← cornerMatrix_mul hv, one_mul]

theorem cornerMatrix_mean (hp : V * Vᴴ = p) {A : ComplexMatrix d}
    {X Y : ComplexMatrix m} (he : (1 / 2 : ℂ) • (X + Y) = Vᴴ * A * V) :
    cornerMatrix V X + cornerMatrix V Y = (2 : ℝ) • (p * A * p) := by
  have hh : X + Y = (2 : ℂ) • (Vᴴ * A * V) := by
    rw [← he, smul_smul]
    norm_num
  rw [cornerMatrix, cornerMatrix, ← Matrix.add_mul, ← Matrix.mul_add, hh,
    Matrix.mul_smul, Matrix.smul_mul, ← hp, ← Complex.coe_smul (2 : ℝ)]
  simp [Matrix.mul_assoc]

end

end B0191
