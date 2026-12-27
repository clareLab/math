module

public import B0080.Rank.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Shared.LinearAlgebra.RankBlocks

@[expose] public section

namespace B0080

open MonoidAlgebra Module

noncomputable section

variable {k Q I J L : Type*} [Field k] [Group Q]

def regularMatrix (A : Matrix I J (MonoidAlgebra k Q)) : Matrix (I × Q) (J × Q) k :=
  Matrix.of fun x y => (A x.1 y.1).coeff (x.2 * y.2⁻¹)

def adjoint (A : Matrix I J (MonoidAlgebra k Q)) : Matrix J I (MonoidAlgebra k Q) :=
  Matrix.of fun j i => (A i j).mapDomain (·⁻¹)

omit [Group Q] in
theorem coeff_mapDomain {G : Type*} (f : G → Q) (a : MonoidAlgebra k G) :
    (a.mapDomain f).coeff = Finsupp.mapDomain f a.coeff :=
  rfl

theorem coeff_mapDomain_inv (a : MonoidAlgebra k Q) (g : Q) :
    (a.mapDomain (·⁻¹)).coeff g = a.coeff g⁻¹ := by
  have h := Finsupp.mapDomain_apply_of_injective inv_injective a.coeff g⁻¹
  simp only [inv_inv] at h
  rw [coeff_mapDomain]
  exact h

theorem coeff_mul_eq_sum [Fintype Q] (a b : MonoidAlgebra k Q) (g : Q) :
    (a * b).coeff g = ∑ h, a.coeff (g * h⁻¹) * b.coeff h := by
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]

theorem regularMatrix_adjoint (A : Matrix I J (MonoidAlgebra k Q)) :
    regularMatrix (adjoint A) = (regularMatrix A).transpose := by
  ext ⟨j, y⟩ ⟨i, x⟩
  simp only [regularMatrix, adjoint, Matrix.of_apply, Matrix.transpose_apply,
    coeff_mapDomain_inv, mul_inv_rev, inv_inv]

theorem regularMatrix_fromBlocks {I' J' : Type*} (A : Matrix I J (MonoidAlgebra k Q))
    (B : Matrix I J' (MonoidAlgebra k Q)) (C : Matrix I' J (MonoidAlgebra k Q))
    (D : Matrix I' J' (MonoidAlgebra k Q)) :
    regularMatrix (Matrix.fromBlocks A B C D) =
      (Matrix.fromBlocks (regularMatrix A) (regularMatrix B) (regularMatrix C)
        (regularMatrix D)).submatrix (Equiv.sumProdDistrib I I' Q)
          (Equiv.sumProdDistrib J J' Q) := by
  ext ⟨i | i, x⟩ ⟨j | j, y⟩ <;> rfl

theorem regularMatrix_zero : regularMatrix (0 : Matrix I J (MonoidAlgebra k Q)) = 0 := by
  ext
  rfl

theorem regularMatrix_smul (c : k) (A : Matrix I J (MonoidAlgebra k Q)) :
    regularMatrix (c • A) = c • regularMatrix A := by
  ext
  rfl

theorem regularMatrix_one [DecidableEq I] [DecidableEq Q] :
    regularMatrix (1 : Matrix I I (MonoidAlgebra k Q)) = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [regularMatrix, Matrix.of_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, one_def, coeff_single, Finsupp.single_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have h : (1 : Q) ≠ x * y⁻¹ := fun h => hxy (mul_inv_eq_one.mp h.symm)
      simp [h, hxy]
  · simp [hij]

theorem regularMatrix_mul [Fintype Q] [Fintype J] (A : Matrix I J (MonoidAlgebra k Q))
    (B : Matrix J L (MonoidAlgebra k Q)) :
    regularMatrix (A * B) = regularMatrix A * regularMatrix B := by
  ext ⟨i, x⟩ ⟨l, z⟩
  simp only [regularMatrix, Matrix.of_apply, Matrix.mul_apply, coeff_sum,
    Finsupp.finsetSum_apply, Fintype.sum_prod_type, coeff_mul_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fintype.sum_equiv (Equiv.mulRight z) _ _ fun h => by
    simp only [Equiv.coe_mulRight, mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]

theorem regularMatrix_blockDiagonal {o : Type*} [DecidableEq o]
    (A : Matrix I J (MonoidAlgebra k Q)) :
    regularMatrix (Matrix.blockDiagonal fun _ : o => A) =
      (Matrix.blockDiagonal fun _ : o => regularMatrix A).submatrix
        (fun x => ((x.1.1, x.2), x.1.2)) (fun y => ((y.1.1, y.2), y.1.2)) := by
  ext ⟨⟨i, b⟩, x⟩ ⟨⟨j, b'⟩, y⟩
  simp only [regularMatrix, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply']
  by_cases h : b = b'
  · simp [h]
  · simp [h]

section Rank

variable [Fintype Q]

theorem rank_regularMatrix_mul_mul {T P : Type*} [Fintype T] [Fintype P] [DecidableEq P]
    (X : Matrix T P (MonoidAlgebra k Q)) (Z : Matrix P T (MonoidAlgebra k Q)) (h : Z * X = 1)
    (R : Matrix P P (MonoidAlgebra k Q)) :
    (regularMatrix (X * R * Z)).rank = (regularMatrix R).rank := by
  refine le_antisymm ?_ ?_
  · rw [regularMatrix_mul, regularMatrix_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have e : R = Z * (X * R * Z) * X := by
      simp only [← Matrix.mul_assoc, h, Matrix.one_mul]
      rw [Matrix.mul_assoc, h, Matrix.mul_one]
    conv_lhs => rw [e]
    rw [regularMatrix_mul, regularMatrix_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_regularMatrix_mul_left [Fintype I] [Fintype J] [DecidableEq I]
    {X X' : Matrix I I (MonoidAlgebra k Q)} (h : X' * X = 1) (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix (X * A)).rank = (regularMatrix A).rank := by
  refine le_antisymm ?_ ?_
  · rw [regularMatrix_mul]
    exact Matrix.rank_mul_le_right _ _
  · have e : A = X' * (X * A) := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    conv_lhs => rw [e]
    rw [regularMatrix_mul]
    exact Matrix.rank_mul_le_right _ _

theorem rank_regularMatrix_mul_right [Fintype J] [DecidableEq J]
    {Y Y' : Matrix J J (MonoidAlgebra k Q)} (h : Y * Y' = 1) (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix (A * Y)).rank = (regularMatrix A).rank := by
  refine le_antisymm ?_ ?_
  · rw [regularMatrix_mul]
    exact Matrix.rank_mul_le_left _ _
  · have e : A = A * Y * Y' := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    conv_lhs => rw [e]
    rw [regularMatrix_mul]
    exact Matrix.rank_mul_le_left _ _

theorem rank_regularMatrix_of_mul_eq_one [Fintype I] [DecidableEq I] [DecidableEq Q]
    {R R' : Matrix I I (MonoidAlgebra k Q)} (h : R * R' = 1) :
    (regularMatrix R).rank = Fintype.card I * Fintype.card Q := by
  have h' : regularMatrix R * regularMatrix R' = 1 := by
    rw [← regularMatrix_mul, h, regularMatrix_one]
  have e := Matrix.rank_mul_eq_right_of_isUnit_det (regularMatrix R)
    (1 : Matrix (I × Q) (I × Q) k) (Matrix.isUnit_det_of_right_inverse h')
  rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_prod] at e
  exact e

theorem rank_regularMatrix_one [Fintype J] [DecidableEq J] [DecidableEq Q] :
    (regularMatrix (1 : Matrix J J (MonoidAlgebra k Q))).rank =
      Fintype.card J * Fintype.card Q :=
  rank_regularMatrix_of_mul_eq_one (R' := 1) (Matrix.mul_one 1)

theorem rank_regularMatrix_fromBlocks_zero_zero {I' J' : Type*} [Fintype I] [Fintype I']
    [Fintype J] [Fintype J']
    (A : Matrix I J (MonoidAlgebra k Q)) (D : Matrix I' J' (MonoidAlgebra k Q)) :
    (regularMatrix (Matrix.fromBlocks A 0 0 D)).rank =
      (regularMatrix A).rank + (regularMatrix D).rank := by
  rw [regularMatrix_fromBlocks, regularMatrix_zero, regularMatrix_zero, Matrix.rank_submatrix,
    Matrix.rank_fromBlocks_zero_zero]

theorem rank_regularMatrix_fromBlocks_zero_diagonal {I' J' : Type*} [Fintype I] [Fintype I']
    [Fintype J] [Fintype J']
    (A : Matrix I J (MonoidAlgebra k Q)) (D : Matrix I' J' (MonoidAlgebra k Q)) :
    (regularMatrix (Matrix.fromBlocks 0 A D 0)).rank =
      (regularMatrix A).rank + (regularMatrix D).rank := by
  have e : Matrix.fromBlocks (0 : Matrix (I × Q) (J' × Q) k) (regularMatrix A) (regularMatrix D)
      (0 : Matrix (I' × Q) (J × Q) k) =
      (Matrix.fromBlocks (regularMatrix A) 0 0 (regularMatrix D)).submatrix (Equiv.refl _)
        (Equiv.sumComm (J' × Q) (J × Q)) := by
    ext (i | i) (j | j) <;> rfl
  rw [regularMatrix_fromBlocks, regularMatrix_zero, regularMatrix_zero, Matrix.rank_submatrix, e,
    Matrix.rank_submatrix, Matrix.rank_fromBlocks_zero_zero]

theorem rank_regularMatrix_adjoint [Fintype I] [Fintype J] (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix (adjoint A)).rank = (regularMatrix A).rank := by
  rw [regularMatrix_adjoint, Matrix.rank_transpose]

theorem rank_regularMatrix_smul [Fintype J] {c : k} (hc : c ≠ 0)
    (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix (c • A)).rank = (regularMatrix A).rank := by
  rw [regularMatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

theorem rank_regularMatrix_blockDiagonal {o : Type*} [Fintype o] [DecidableEq o] [Fintype I]
    [Fintype J]
    (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix (Matrix.blockDiagonal fun _ : o => A)).rank =
      Fintype.card o * (regularMatrix A).rank := by
  let e₁ : (I × o) × Q ≃ (I × Q) × o :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : (J × o) × Q ≃ (J × Q) × o :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [regularMatrix_blockDiagonal]
  rw [show (Matrix.blockDiagonal fun _ : o => regularMatrix A).submatrix
      (fun x : (I × o) × Q => ((x.1.1, x.2), x.1.2))
      (fun y : (J × o) × Q => ((y.1.1, y.2), y.1.2)) =
      (Matrix.blockDiagonal fun _ : o => regularMatrix A).submatrix e₁ e₂ from rfl,
    Matrix.rank_submatrix, Matrix.rank_blockDiagonal, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

end Rank

end

end B0080
