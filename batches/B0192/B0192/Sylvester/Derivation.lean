module

public import B0192.Sylvester.MatrixRepresentation

@[expose] public section

namespace B0192

universe u

open Matrix

variable {R : Type u} [Ring R] {D S : Type*} [DivisionRing D] [Ring S]
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

theorem eq_zero_of_columnRank_eq_zero {A : Matrix ι κ D} (h : columnRank A = 0) : A = 0 := by
  obtain ⟨B, X, _, _, hA, -⟩ := exists_factorization A
  have : IsEmpty (Fin (columnRank A)) := by rw [h]; infer_instance
  rw [hA]
  ext i j
  simp [Matrix.mul_apply]

theorem DivRep.IsUniversal.columnRank_rectangular {U : DivRep R}
    (hu : U.IsUniversal) (hR : IsSylvesterDomain R) (A : Matrix ι κ R) :
    columnRank (A.map U.map) = innerRank A := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  have h := hu.rightRank_eq_innerRank hR (A.submatrix e f)
  rwa [rightRank_eq_columnRank, ← Matrix.submatrix_map, columnRank_submatrix,
    innerRank_submatrix_equiv] at h

theorem exists_factorization_of_innerRank_eq (f : R →+* D) (A : Matrix ι κ R)
    (h : columnRank (A.map f) = innerRank A)
    (Y : Matrix μ ι D) (X : Matrix κ σ D) (hy : Y * A.map f = 0) (hx : A.map f * X = 0) :
    ∃ (n : ℕ) (P : Matrix ι (Fin n) R) (Q : Matrix (Fin n) κ R),
      A = P * Q ∧ Y * P.map f = 0 ∧ Q.map f * X = 0 := by
  obtain ⟨n, P, Q, hn, hpq⟩ := exists_eq_mul_innerRank A
  have ha : A.map f = P.map f * Q.map f := by rw [hpq, Matrix.map_mul]
  have hr : columnRank (P.map f * Q.map f) = n := by rw [← ha, h, hn]
  rw [ha, ← Matrix.mul_assoc] at hy
  rw [ha, Matrix.mul_assoc] at hx
  refine ⟨n, P, Q, hpq, eq_zero_of_columnRank_eq_zero ?_, eq_zero_of_columnRank_eq_zero ?_⟩
  · have hh := columnRank_add_le_of_mul_eq_zero hy
    have hl := columnRank_mul_le_right (P.map f) (Q.map f)
    rw [Fintype.card_fin] at hh
    omega
  · have hh := columnRank_add_le_of_mul_eq_zero hx
    have hl := columnRank_mul_le_left (P.map f) (Q.map f)
    rw [Fintype.card_fin] at hh
    omega

omit [Fintype ι] [Fintype μ] in
theorem map_matrix_mul_of_leibniz (g : R →+* S) (δ : R →+ S)
    (hd : ∀ a b, δ (a * b) = δ a * g b + g a * δ b)
    (A : Matrix ι κ R) (B : Matrix κ μ R) :
    (A * B).map δ = A.map δ * B.map g + A.map g * B.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hd, Finset.sum_add_distrib,
    Matrix.add_apply]

theorem mul_derivation_mul_eq_zero {U : DivRep R} (hu : U.IsUniversal)
    (hR : IsSylvesterDomain R) (g : U.D →+* S) (δ : R →+ S)
    (hd : ∀ a b, δ (a * b) = δ a * g (U.map b) + g (U.map a) * δ b)
    (A : Matrix ι κ R) (Y : Matrix μ ι U.D) (X : Matrix κ σ U.D)
    (hy : Y * A.map U.map = 0) (hx : A.map U.map * X = 0) :
    Y.map g * A.map δ * X.map g = 0 := by
  obtain ⟨n, P, Q, he, hp, hq⟩ := exists_factorization_of_innerRank_eq U.map A
    (hu.columnRank_rectangular hR A) Y X hy hx
  have h₁ : Y.map g * P.map (g.comp U.map) = 0 := by
    change Y.map g * (P.map U.map).map g = _
    rw [← Matrix.map_mul, hp, Matrix.map_zero _ (map_zero g)]
  have h₂ : Q.map (g.comp U.map) * X.map g = 0 := by
    change (Q.map U.map).map g * X.map g = _
    rw [← Matrix.map_mul, hq, Matrix.map_zero _ (map_zero g)]
  rw [he, map_matrix_mul_of_leibniz (g.comp U.map) δ hd, Matrix.mul_add,
    ← Matrix.mul_assoc _ (P.map (g.comp U.map)), h₁, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc, Matrix.mul_assoc, h₂, Matrix.mul_zero, Matrix.mul_zero]

end B0192
