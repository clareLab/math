module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0189

open Matrix

variable {K : Type} [CommRing K]

def tetrahedronMatrix (K : Type) [CommRing K] : Matrix (Fin 4) (Fin 3) K :=
  !![1, 1, 1; -1, -1, 1; -1, 1, -1; 1, -1, -1]

theorem tetrahedronMatrix_mul_transpose (i j : Fin 4) :
    (tetrahedronMatrix K * (tetrahedronMatrix K)ᵀ) i j =
      if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem transpose_mul_tetrahedronMatrix :
    (tetrahedronMatrix K)ᵀ * tetrahedronMatrix K = (4 : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def constantOffDiagonal (a b : K) : Matrix (Fin 4) (Fin 4) K :=
  of fun i j => if i = j then a else b

theorem constantOffDiagonal_mul (a b c d : K) :
    constantOffDiagonal a b * constantOffDiagonal c d =
      constantOffDiagonal (a * c + 3 * b * d) (a * d + b * c + 2 * b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [constantOffDiagonal, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem constantOffDiagonal_gram {u : K} (hu : u * u + 1 = 6 * u) :
    constantOffDiagonal (2 * (6 - u) - 13) 1 * constantOffDiagonal (2 * u - 13) 1 =
      constantOffDiagonal 20 (-12) := by
  rw [constantOffDiagonal_mul]
  congr 1
  · have he : u * u = 6 * u - 1 := eq_sub_of_add_eq hu
    calc _ = 24 * u - 4 * (u * u) + 16 := by ring
      _ = 20 := by rw [he]; ring
  · ring

theorem constantOffDiagonal_inverse :
    constantOffDiagonal (20 : K) (-12) * constantOffDiagonal 1 (-3) =
      constantOffDiagonal 128 0 := by
  rw [constantOffDiagonal_mul]
  congr 1 <;> ring

theorem tetrahedron_pairing (i j : Fin 4) :
    constantOffDiagonal (1 : K) (-3) i j *
      (tetrahedronMatrix K * (tetrahedronMatrix K)ᵀ) i j = 3 := by
  rw [tetrahedronMatrix_mul_transpose, constantOffDiagonal, Matrix.of_apply]
  split <;> ring

end B0189
