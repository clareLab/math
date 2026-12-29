module

public import B0189.Incidence.UnitDirections

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.UnitColumn

open Matrix Axes
open scoped Kronecker ComplexOrder

def standard (i : Fin 3) : UnitColumn where
  vector := Matrix.of fun j _ => if j = i then 1 else 0
  norm := by
    ext j k
    rw [Subsingleton.elim j k]
    simp [Matrix.mul_apply]

theorem standard_orthogonal {i j : Fin 3} (h : i ≠ j) :
    (standard i).vectorᴴ * (standard j).vector = 0 := by
  ext u v
  simp [standard, Matrix.mul_apply, h.symm]

theorem standard_sum :
    (standard 0).projection.val + (standard 1).projection.val +
      (standard 2).projection.val = 1 := by
  let f (i : Fin 3) := (standard i).vector * (standard i).vectorᴴ
  have he : f 0 + f 1 + f 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [f, standard, Matrix.mul_apply, Matrix.one_apply]
  have ha (A B : Matrix (Fin 3) (Fin 3) ℂ) :
      amplification A + amplification B = amplification (A + B) := by
    rw [amplification, amplification, amplification, add_kronecker]
    rfl
  change amplification (f 0) + amplification (f 1) + amplification (f 2) = 1
  rw [ha, ha, he, amplification, one_kronecker_one, submatrix_one_equiv]

def tetrahedron (i : Fin 4) : UnitColumn :=
  normalize (tetrahedronRow i)ᴴ (3 / 4) (by norm_num)
    (by rw [conjTranspose_conjTranspose, tetrahedronRow_norm]; norm_num)

theorem tetrahedron_projection (i : Fin 4) :
    (tetrahedron i).projection.val = rayProjection i := by
  rw [tetrahedron, normalize_projection, conjTranspose_conjTranspose,
    rayProjection, ← amplification_smul, tetrahedronEffect]
  norm_num

def opposite (j : Fin 3) (h : (0 : Fin 3) ≠ j) (b : Bool) : UnitColumn :=
  if b then (standard 0).plus (standard j) (standard_orthogonal h)
  else (standard 0).minus (standard j) (standard_orthogonal h)

theorem perpendicular (i : Fin 4) (j : Fin 3) (h : (0 : Fin 3) ≠ j) (b : Bool)
    (hz : tetrahedronMatrix ℂ i 0 =
      if b then -tetrahedronMatrix ℂ i j else tetrahedronMatrix ℂ i j) :
    (tetrahedron i).vectorᴴ * (opposite j h b).vector = 0 := by
  have he (k : Fin 3) : tetrahedronRow i * (standard k).vector =
      (tetrahedronMatrix ℂ i k / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext u v
    rw [Subsingleton.elim v u]
    simp [tetrahedronRow, standard, Matrix.mul_apply, mul_ite]
  cases b <;> simp at hz <;>
    simp [opposite, tetrahedron, plus, minus, normalize, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_sub, he, hz, neg_div]

theorem first_orthogonal (i : Fin 4) :
    (tetrahedron i).vectorᴴ * (opposite 1 (by decide) (secondSign i)).vector = 0 := by
  apply perpendicular
  fin_cases i <;> norm_num [secondSign, tetrahedronMatrix]

theorem second_orthogonal (i : Fin 4) :
    (tetrahedron i).vectorᴴ * (opposite 2 (by decide) (thirdSign i)).vector = 0 := by
  apply perpendicular
  fin_cases i <;> norm_num [thirdSign, tetrahedronMatrix]

end B0189.Incidence.MeasurementRow.UnitColumn

end
