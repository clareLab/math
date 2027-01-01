module

public import B0194.Rank.RowRank

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {R E Q : Type*} [Ring R] [DivisionRing E] [Fintype Q] [DecidableEq Q]
  (φ : R →+* Matrix Q Q E)

def representationMatrix {ι κ : Type*} (A : Matrix ι κ R) : Matrix (ι × Q) (κ × Q) E :=
  fun p q => φ (A p.1 q.1) p.2 q.2

theorem representationMatrix_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ R) (B : Matrix κ μ R) :
    representationMatrix φ (A * B) = representationMatrix φ A * representationMatrix φ B := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [representationMatrix, Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]

theorem representationMatrix_one (m : ℕ) :
    representationMatrix φ (1 : Mat R m m) = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases h : i = j <;> simp [representationMatrix, Matrix.one_apply, h]

def sumProductEquiv (m n : ℕ) (Q : Type*) :
    Fin (m + n) × Q ≃ (Fin m × Q) ⊕ (Fin n × Q) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl Q)).trans (Equiv.sumProdDistrib _ _ _)

theorem representationMatrix_upperTriangular {m n s t : ℕ}
    (A : Mat R m n) (C : Mat R m t) (B : Mat R s t) :
    representationMatrix φ (upperTriangular A C B) =
      (fromBlocks (representationMatrix φ A) (representationMatrix φ C) 0
        (representationMatrix φ B)).submatrix (sumProductEquiv m s Q) (sumProductEquiv n t Q) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [representationMatrix, upperTriangular, submatrix_apply, sumProductEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply]
  cases h : finSumFinEquiv.symm i <;> cases k : finSumFinEquiv.symm j <;>
    simp [h, k, representationMatrix]

variable [Nonempty Q]

def representationRank : SylvesterRank R where
  rank A := (rowRank (representationMatrix φ A) : ℝ) / Fintype.card Q
  rank_nonneg _ := by positivity
  rank_zero m n := by
    have hz : representationMatrix φ (0 : Mat R m n) = 0 := by
      ext
      simp [representationMatrix]
    rw [hz, rowRank_zero, Nat.cast_zero, zero_div]
  rank_one := by
    rw [representationMatrix_one, rowRank_one, Fintype.card_prod, Fintype.card_fin, one_mul]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  rank_mul_le_left A B := by
    rw [representationMatrix_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (rowRank_mul_le (representationMatrix φ A) (representationMatrix φ B)).1
  rank_mul_le_right A B := by
    rw [representationMatrix_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (rowRank_mul_le (representationMatrix φ A) (representationMatrix φ B)).2
  rank_directSum A B := by
    have hz : ∀ a b, representationMatrix φ (0 : Mat R a b) = 0 := by
      intro a b
      ext
      simp [representationMatrix]
    unfold directSum
    rw [show (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      upperTriangular A 0 B from rfl, representationMatrix_upperTriangular,
      rowRank_submatrix_equiv, hz, (rowRank_fromBlocks _ 0 _).2, Nat.cast_add, add_div]
  le_rank_upperTriangular A C B := by
    rw [representationMatrix_upperTriangular, rowRank_submatrix_equiv, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (rowRank_fromBlocks (representationMatrix φ A) (representationMatrix φ C)
      (representationMatrix φ B)).1

end B0194
