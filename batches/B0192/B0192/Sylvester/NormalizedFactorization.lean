module

public import B0192.Sylvester.FullSubmatrix
public import B0192.Sylvester.ScalarFactorization

public section

namespace B0192

open Matrix

variable {E D : Type*} [DivisionRing E] [DivisionRing D] {ι κ μ : Type*}
  [Fintype κ] {f : E →+* D} {Z : Matrix κ μ D}

theorem IndependentRowsOver.mul_of_isUnit [DecidableEq κ] (hi : IndependentRowsOver f Z)
    {A : Matrix κ κ E} (ha : IsUnit A) : IndependentRowsOver f (A.map f * Z) := by
  intro c hc
  let R : Matrix Unit κ E := of fun _ j => c j
  have he : (R * A).map f * Z = 0 := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
    ext i j
    exact hc j
  have hr := hi.eq_zero _ he
  have hz : R = 0 := by
    have h := congrArg (fun M => M * Ring.inverse A) hr
    change R * A * Ring.inverse A = 0 * Ring.inverse A at h
    rwa [Matrix.mul_assoc, Ring.mul_inverse_cancel _ ha, Matrix.mul_one, Matrix.zero_mul] at h
  exact fun j => congrArg (fun M => M () j) hz

theorem exists_invertible_rows [Fintype ι] {n : ℕ} (W : Matrix ι (Fin n) E)
    (hw : columnRank W = n) : ∃ r : Fin n → ι, IsUnit (W.submatrix r id) := by
  have h := (isSylvesterDomain_divisionRing E).exists_full_submatrix W
  rw [← columnRank_eq_innerRank W, hw] at h
  obtain ⟨r, c, he⟩ := h
  have hl := columnRank_submatrix_le (W.submatrix r id) id c
  rw [← columnRank_eq_innerRank] at he
  change columnRank (W.submatrix r c) ≤ _ at hl
  refine ⟨r, isUnit_of_columnRank_eq ?_⟩
  apply le_antisymm (columnRank_le_card _)
  rw [Fintype.card_fin]
  exact he.symm.trans_le hl

theorem exists_normalized_factorization [Fintype ι] (f : E →+* D) (X : Matrix ι μ D) :
    ∃ (n : ℕ) (W : Matrix ι (Fin n) E) (Z : Matrix (Fin n) μ D) (r : Fin n → ι),
      X = W.map f * Z ∧ W.submatrix r id = 1 ∧ IndependentRowsOver f Z := by
  obtain ⟨n, W, Z, hz, hw, hi⟩ := exists_scalar_factorization f X
  obtain ⟨r, hr⟩ := exists_invertible_rows W hw
  let A := W.submatrix r id
  refine ⟨n, W * Ring.inverse A, A.map f * Z, r, ?_, ?_, hi.mul_of_isUnit hr⟩
  · rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, Ring.inverse_mul_cancel A hr,
      Matrix.mul_one, hz]
  · exact Ring.mul_inverse_cancel A hr

end B0192
