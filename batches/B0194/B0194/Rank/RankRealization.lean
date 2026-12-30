module

public import B0194.Rank.RelationBlocks

@[expose] public noncomputable section

namespace B0194

universe u

variable {R : Type u} [Ring R] (ρ : SylvesterRank R)

namespace PP

def endRank : SylvesterRank (End ρ) where
  rank := matrixRank
  rank_nonneg := matrixRank_nonneg
  rank_zero := fun _ _ => matrixRank_zero
  rank_one := by
    have h := matrixRank_map ρ (1 : Mat R 1 1)
    rw [Matrix.map_one _ (map_zero _) (map_one _), ρ.rankOf_fin, ρ.rank_one] at h
    exact h
  rank_mul_le_left := fun A B => (matrixRank_mul A B).1
  rank_mul_le_right := fun A B => (matrixRank_mul A B).2
  rank_directSum := by
    intro m n s t A B
    rw [directSum, matrixRank_reindex, matrixRank_diagonal]
  le_rank_upperTriangular := by
    intro m n s t A C B
    rw [upperTriangular, matrixRank_reindex]
    exact matrixRank_triangular A C B

theorem endRank_map {m n : ℕ} (A : Mat R m n) :
    (endRank ρ).rank (A.map (scalar ρ)) = ρ.rank A :=
  (matrixRank_map ρ A).trans (ρ.rankOf_fin A)

theorem endRank_isUnit (n : ℕ) (A : Mat (End ρ) n n)
    (h : (endRank ρ).rank A = n) : IsUnit A := by
  apply matrixRank_isUnit
  rw [Fintype.card_fin]
  exact h

end PP

theorem SylvesterRank.exists_realization :
    ∃ (U : Type (u + 1)) (_ : Ring U) (φ : R →+* U) (p : SylvesterRank U),
      (∀ m n (A : Mat R m n), p.rank (A.map φ) = ρ.rank A) ∧
      (∀ m n (A : Mat U m n), p.rank A = 0 → A = 0) ∧
      (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) :=
  ⟨PP.End ρ, inferInstance, PP.scalar ρ, PP.endRank ρ, fun _ _ => PP.endRank_map ρ,
    fun _ _ => PP.matrixRank_faithful, PP.endRank_isUnit ρ⟩

end B0194
