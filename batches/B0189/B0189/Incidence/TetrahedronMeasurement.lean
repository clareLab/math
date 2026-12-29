module

public import B0189.Incidence.AxisMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Matrix
open scoped ComplexOrder Kronecker

def tetrahedronRow (i : Fin 4) : Matrix (Fin 1) (Fin 3) ℂ :=
  Matrix.of fun _ j => tetrahedronMatrix ℂ i j / 2

def tetrahedronEffect (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  (tetrahedronRow i)ᴴ * tetrahedronRow i

theorem tetrahedronRow_norm (i : Fin 4) :
    tetrahedronRow i * (tetrahedronRow i)ᴴ = (3 / 4 : ℂ) • 1 := by
  ext j k
  rw [Subsingleton.elim j k]
  fin_cases i <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, tetrahedronRow, tetrahedronMatrix]

theorem tetrahedronEffect_square (i : Fin 4) :
    tetrahedronEffect i * tetrahedronEffect i = (3 / 4 : ℂ) • tetrahedronEffect i := by
  rw [tetrahedronEffect, ← Matrix.mul_assoc, Matrix.mul_assoc _ (tetrahedronRow i),
    tetrahedronRow_norm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem tetrahedronEffect_total : ∑ i, tetrahedronEffect i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.sum_apply, tetrahedronEffect,
    Matrix.mul_apply, Fin.sum_univ_succ, tetrahedronRow, tetrahedronMatrix, Matrix.one_apply]

def tensorIndex : Fin 6 ≃ Fin 3 × Fin 2 :=
  (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)).symm

def amplification (A : Matrix (Fin 3) (Fin 3) ℂ) : Effect :=
  (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix tensorIndex tensorIndex

theorem amplification_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    amplification A * amplification B = amplification (A * B) := by
  rw [amplification, amplification, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem amplification_smul (z : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    amplification (z • A) = z • amplification A := by
  rw [amplification, smul_kronecker]
  rfl

theorem amplified_total : ∑ i, amplification (tetrahedronEffect i) = 1 := by
  have he : ∑ i, tetrahedronEffect i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← kronecker_sum_left, tetrahedronEffect_total, one_kronecker_one]
  rw [← submatrix_one_equiv tensorIndex, ← he]
  ext i j
  simp only [amplification, Matrix.sum_apply, submatrix_apply]

theorem amplified_ne_zero (i : Fin 4) : amplification (tetrahedronEffect i) ≠ 0 := by
  intro hz
  have he := congrFun (congrFun hz (tensorIndex.symm (0, 0))) (tensorIndex.symm (0, 0))
  simp only [amplification, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply,
    Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at he
  fin_cases i <;> norm_num [tetrahedronEffect, Matrix.mul_apply, Fin.sum_univ_succ,
    tetrahedronRow, tetrahedronMatrix] at he

namespace MeasurementRow

def tetrahedron (X Y : Fin 4 → Fin 5 → ℂ) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) : MeasurementRow where
  n := 4
  effect i := amplification (tetrahedronEffect i)
  positive i := ((posSemidef_conjTranspose_mul_self (tetrahedronRow i)).kronecker
    PosSemidef.one).submatrix _
  total := amplified_total
  X := X
  Y := Y
  diagonal := h

theorem tetrahedron_four (X Y : Fin 4 → Fin 5 → ℂ) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) :
    (tetrahedron X Y h).FourOutcomes := by
  refine ⟨rfl, fun i : Fin 4 => ⟨amplified_ne_zero i, ?_⟩⟩
  change amplification (tetrahedronEffect i) * amplification (tetrahedronEffect i) =
    (3 / 4 : ℂ) • amplification (tetrahedronEffect i)
  rw [amplification_mul, tetrahedronEffect_square, amplification_smul]

end MeasurementRow

end B0189.Incidence

end
