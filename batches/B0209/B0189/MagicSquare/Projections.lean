module

public import B0189.MagicSquare.Compression

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Matrix Statements
open scoped ComplexOrder

def pureProjection (s : SquareOutcome) : Operator :=
  ((weight s : ℂ)⁻¹) • (ket s * (ket s)ᴴ)

theorem pureProjection_positive (s : SquareOutcome) : (pureProjection s).PosSemidef := by
  have he : (weight s : ℂ)⁻¹ = (((weight s : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [pureProjection, he, Complex.coe_smul]
  exact posSemidef_smul_of_nonneg (posSemidef_self_mul_conjTranspose _) (by positivity)

theorem pureProjection_squared (s : SquareOutcome) :
    pureProjection s * pureProjection s = pureProjection s := by
  have h : (weight s : ℂ) ≠ 0 := by exact_mod_cast (weight_pos s).ne'
  rw [pureProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ket s)ᴴ, ket_mul, pairing_self, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Int.cast_natCast, smul_smul _ (weight s : ℂ), inv_mul_cancel₀ h, one_smul]

theorem pureProjection_mul {s t : SquareOutcome} (h : pairing s t = 0) :
    pureProjection s * pureProjection t = 0 := by
  rw [pureProjection, pureProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ket s)ᴴ, ket_mul, h]
  simp

def coefficient (i : Fin 6) (x : Outcome) (j k : Fin 4) : ℤ :=
  amplitude (i, x) j * amplitude (i, x) k

set_option maxHeartbeats 800000 in
theorem orthogonality : ∀ (i : Fin 6) (j k : Fin 4),
    coefficient i (true, true) j k + coefficient i (true, false) j k +
    (coefficient i (false, true) j k + coefficient i (false, false) j k) =
    if j = k then (weight (i, (false, false)) : ℤ) else 0 := by decide +kernel

theorem pureProjection_apply (i : Fin 6) (x : Outcome) (j k : Fin 4) :
    pureProjection (i, x) j k =
    (weight (i, (false, false)) : ℂ)⁻¹ * coefficient i x j k := by
  simp [pureProjection, ket, Matrix.mul_apply, coefficient, weight]

theorem pureProjection_total (i : Fin 6) : ∑ x : Outcome, pureProjection (i, x) = 1 := by
  have h : (weight (i, (false, false)) : ℂ) ≠ 0 := by
    exact_mod_cast (weight_pos (i, (false, false))).ne'
  ext j k
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [pureProjection_apply, ← mul_add, ← Int.cast_add, orthogonality]
  split <;> simp_all [Matrix.one_apply]

theorem pureProjection_context (i : Fin 6) :
    IsContext (fun x => pureProjection (i, x)) 1 := by
  refine ⟨pureProjection_total i, ?_⟩
  intro x y
  split
  · subst y
    exact pureProjection_squared _
  · exact pureProjection_mul (pairing_context i x y ‹_›)

theorem pureProjection_square :
    IsSquare (fun i x => pureProjection (rowIndex i x))
      (fun j y => pureProjection (columnIndex j y)) 1 :=
  ⟨fun i => pureProjection_context (rowIndex i (false, false)).1,
    fun j => pureProjection_context (columnIndex j (false, false)).1,
    fun i j x y h => pureProjection_mul (pairing_cross i j x y h)⟩

end B0189.MagicSquare

end
