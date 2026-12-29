module

public import B0189.MagicSquare.Vectors
public import B0189.Petz.RadiusLaws

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Matrix Statements
open scoped ComplexOrder

abbrev Operator := Matrix (Fin 4) (Fin 4) ℂ

def center : Operator := diagonal ![31, 29, 29, 29]

def reciprocal : Operator := diagonal ![1 / 31, 1 / 29, 1 / 29, 1 / 29]

theorem center_positive : center.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem center_trace : center.trace = 118 := by
  norm_num [center, trace_diagonal, Fin.sum_univ_succ]

theorem reciprocal_positive : reciprocal.PosSemidef := by
  rw [reciprocal, posSemidef_diagonal_iff]
  intro i
  have h := Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 31)
  have k := Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 29)
  push_cast at h k
  fin_cases i
  · exact h
  · exact k
  · exact k
  · exact k

theorem center_reciprocal : center * reciprocal = 1 := by
  rw [center, reciprocal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

def ket (s : SquareOutcome) : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of fun i _ => amplitude s i

theorem ket_mul (s t : SquareOutcome) :
    (ket s)ᴴ * ket t = (pairing s t : ℂ) • 1 := by
  ext i j
  rw [Subsingleton.elim j i]
  simp [ket, pairing, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

theorem overlap_lt : ∀ s, overlap s < 62 := by decide +kernel

def compression (s : SquareOutcome) : ℝ := (62 - overlap s : ℕ) * (weight s : ℝ) / 1798

theorem compression_pos (s : SquareOutcome) : 0 < compression s := by
  have h := weight_pos s
  have k := Nat.sub_pos_of_lt (overlap_lt s)
  unfold compression
  positivity

theorem ket_reciprocal (s : SquareOutcome) :
    (ket s)ᴴ * reciprocal * ket s = (compression s : ℂ) • 1 := by
  have h : (amplitude s 0 : ℂ) * amplitude s 0 + (amplitude s 1 : ℂ) * amplitude s 1 +
      (amplitude s 2 : ℂ) * amplitude s 2 + (amplitude s 3 : ℂ) * amplitude s 3 =
      (weight s : ℂ) := by
    exact_mod_cast pairing_self s
  have k : 4 * (amplitude s 0 : ℂ) * amplitude s 0 = (overlap s : ℂ) * weight s := by
    exact_mod_cast amplitude_zero s
  ext i j
  rw [Subsingleton.elim j i]
  simp [reciprocal, Matrix.mul_apply, ket, Fin.sum_univ_succ,
    compression, Nat.cast_sub (overlap_lt s).le]
  linear_combination (1 / 29 : ℂ) * h - (1 / 1798 : ℂ) * k

def ray (s : SquareOutcome) : Operator :=
  ((compression s)⁻¹ : ℝ) • (ket s * (ket s)ᴴ)

theorem ray_positive (s : SquareOutcome) : (ray s).PosSemidef :=
  posSemidef_smul_of_nonneg (posSemidef_self_mul_conjTranspose _) (inv_nonneg.mpr
    (compression_pos s).le)

theorem ray_trace (s : SquareOutcome) :
    (ray s).trace.re = 1798 / (62 - overlap s : ℕ) := by
  rw [ray, trace_smul, trace_mul_comm, ket_mul, pairing_self, trace_smul, trace_one]
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  simp [compression]
  have hw : (weight s : ℝ) ≠ 0 := by exact_mod_cast (weight_pos s).ne'
  have hn : ((62 - overlap s : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt (overlap_lt s)).ne'
  field_simp

theorem ray_orthogonal {s t : SquareOutcome} (h : pairing s t = 0) : ray s * ray t = 0 := by
  rw [ray, ray, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ket s)ᴴ, ket_mul, h]
  simp

theorem ray_reciprocal (s : SquareOutcome) : ray s * reciprocal * ray s = ray s := by
  have h := (compression_pos s).ne'
  rw [ray, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc (ket s), Matrix.mul_assoc (ket s),
    ← Matrix.mul_assoc _ (ket s), ket_reciprocal, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Complex.coe_smul, smul_smul _ (compression s), inv_mul_cancel₀ h,
    one_smul]

theorem ray_le (s : SquareOutcome) : (center - ray s).PosSemidef := by
  have h := reciprocal_positive.conjTranspose_mul_mul_same (center - ray s)
  rw [conjTranspose_sub, center_positive.isHermitian.eq, (ray_positive s).isHermitian.eq,
    Matrix.sub_mul, Matrix.sub_mul, center_reciprocal, Matrix.one_mul, Matrix.mul_sub,
    ray_reciprocal, Matrix.mul_assoc,
    mul_eq_one_comm.mp center_reciprocal, Matrix.mul_one, sub_self, sub_zero] at h
  exact h

end B0189.MagicSquare

end
