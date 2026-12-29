module

public import B0188.ProP.RegularRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix MonoidAlgebra

universe u v

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {a b m : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p] (hc : IsPGroup p C)

include hc in
theorem exists_isUnit_submatrix (A : Mat (MonoidAlgebra k C) a b)
    (hm : m ≤ augmentationRank A) :
    ∃ (i : Fin m → Fin a) (j : Fin m → Fin b), IsUnit (A.submatrix i j) := by
  let φ := mapDomainAlgHom k k (1 : C →* Unit)
  obtain ⟨i, j, h⟩ := exists_det_submatrix_ne_zero (regularMatrix (A.map φ)) hm
  let B := A.submatrix (fun l => (i l).1) (fun l => (j l).1)
  have he : (regularMatrix (A.map φ)).submatrix i j =
      (regularMatrix (B.map φ)).submatrix (fun l => (l, ())) (fun l => (l, ())) := by
    ext x y
    simp only [regularMatrix, Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply, B]
  have hr := rank_submatrix_le (regularMatrix (B.map φ)) (fun l => (l, ())) (fun l => (l, ()))
  rw [← he, rank_of_det_ne_zero h, Fintype.card_fin] at hr
  obtain ⟨u, hu⟩ := isUnit_of_regularRank (B.map φ) (by rwa [Fintype.card_unit, mul_one])
  exact ⟨_, _, isUnit_of_map_rightInverse hc (1 : C →* Unit) B u.inv
    (by change B.map φ * _ = _; rw [← hu, Units.val_inv])⟩

omit [CharP k p] [Fintype C] in
theorem exists_mul_eq_one_of_submatrix (A : Mat (MonoidAlgebra k C) a b)
    (i : Fin m → Fin a) (j : Fin m → Fin b) (hu : IsUnit (A.submatrix i j)) :
    ∃ (L : Mat (MonoidAlgebra k C) m a) (R : Mat (MonoidAlgebra k C) b m),
      L * (A * R) = 1 := by
  classical
  let U := (1 : Mat (MonoidAlgebra k C) a a).submatrix i id
  let R := (1 : Mat (MonoidAlgebra k C) b b).submatrix id j
  have he : U * (A * R) = A.submatrix i j := by
    change ((1 : Mat (MonoidAlgebra k C) a a) *
      (A * (1 : Mat (MonoidAlgebra k C) b b))).submatrix i j = _
    rw [Matrix.mul_one, Matrix.one_mul]
  obtain ⟨u, h⟩ := hu
  exact ⟨u.inv * U, R, by rw [Matrix.mul_assoc, he, ← h, Units.inv_val]⟩

omit [CharP k p] in
theorem mul_eq_of_rank_le (A : Mat (MonoidAlgebra k C) a b)
    (L : Mat (MonoidAlgebra k C) m a) (R : Mat (MonoidAlgebra k C) b m)
    (hl : L * (A * R) = 1) (hr : (regularMatrix A).rank ≤ m * Fintype.card C) :
    A * R * L * A = A := by
  classical
  have hle := rank_mul_le_right (regularMatrix L) (regularMatrix (A * R))
  rw [← regularMatrix_mul, hl, regularMatrix_one, rank_one, Fintype.card_prod,
    Fintype.card_fin] at hle
  have hspan : LinearMap.range (regularMatrix (A * R)).mulVecLin =
      LinearMap.range (regularMatrix A).mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le _ (hr.trans hle)
    rintro _ ⟨x, rfl⟩
    exact ⟨regularMatrix R *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, regularMatrix_mul]; rfl⟩
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le _ _ hspan.ge
  calc
    _ = A * R * L * (A * R * X) := by rw [hx]
    _ = A := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hl, Matrix.one_mul, hx]

include hc in
theorem exists_innerInverse_iff_rank (A : Mat (MonoidAlgebra k C) a b) :
    (∃ B, A * B * A = A) ↔
      (regularMatrix A).rank = augmentationRank A * Fintype.card C := by
  constructor
  · rintro ⟨B, hb⟩
    exact rank_eq_of_innerInverse hc A B hb
  intro hr
  obtain ⟨i, j, hu⟩ := exists_isUnit_submatrix hc A le_rfl
  obtain ⟨L, R, hl⟩ := exists_mul_eq_one_of_submatrix A i j hu
  have he := mul_eq_of_rank_le A L R hl hr.le
  exact ⟨R * L, by rw [← Matrix.mul_assoc, he]⟩

include hc in
theorem exists_factorization_of_idempotent (A : Mat (MonoidAlgebra k C) b b)
    (ha : A * A = A) :
    ∃ (m : ℕ) (Y : Mat (MonoidAlgebra k C) b m) (Z : Mat (MonoidAlgebra k C) m b),
      A = Y * Z ∧ Z * Y = 1 := by
  obtain ⟨i, j, hu⟩ := exists_isUnit_submatrix hc A le_rfl
  obtain ⟨L, R, hl⟩ := exists_mul_eq_one_of_submatrix A i j hu
  have he := mul_eq_of_rank_le A L R hl (rank_of_idempotent hc A ha).le
  exact ⟨_, A * R, L * A, by rw [← Matrix.mul_assoc, he],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ha, hl]⟩

end B0188
