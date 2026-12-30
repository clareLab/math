module

public import B0192.Sylvester.Universal
public import Mathlib.Data.Matrix.Composition

@[expose] public section

namespace B0192

universe u

open Matrix

variable {R : Type u} [Ring R] {D : Type*} [DivisionRing D] {ι κ μ σ : Type*}

theorem comp_mul_comp [Fintype κ] [Fintype σ] (A : Matrix ι κ (Matrix σ σ D))
    (B : Matrix κ μ (Matrix σ σ D)) :
    Matrix.comp ι μ σ σ D (A * B) =
      Matrix.comp ι κ σ σ D A * Matrix.comp κ μ σ σ D B := by
  ext i j
  simp only [Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem columnRank_comp_le_innerRank [Fintype κ] [Fintype σ] [DecidableEq σ]
    (f : R →+* Matrix σ σ D) (A : Matrix ι κ R) :
    columnRank (Matrix.comp ι κ σ σ D (A.map f)) ≤ Fintype.card σ * innerRank A := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  rw [← hr, h, Matrix.map_mul, comp_mul_comp]
  refine (columnRank_mul_le_left _ _).trans ((columnRank_le_card _).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

theorem DivRep.IsUniversal.rightRank_eq_innerRank {i : DivRep R} (hi : i.IsUniversal)
    (hR : IsSylvesterDomain R) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    rightRank (A.map i.map) = innerRank A := by
  obtain ⟨j, hj, he⟩ := sylvesterUniversal R hR
  rw [← he]
  exact le_antisymm (hj.2.2 i m n A) (hi.2.2 j m n A)

theorem sylvesterMatrixRank : SylvesterMatrixRank.{u} := by
  intro R _ hR i hi D _ d f m n A
  rw [hi.rightRank_eq_innerRank hR]
  have h := columnRank_comp_le_innerRank f A
  rw [Fintype.card_fin] at h
  exact h

end B0192
