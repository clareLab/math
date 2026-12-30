module

public import B0194.Rank.RankCongruence
public import B0194.Rank.RepresentationRank

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {U C : Type*} [Ring U] {l m n s t : ℕ}

def flatten {ι κ : Type*} (A : Matrix ι κ (Matrix C C U)) :
    Matrix (ι × C) (κ × C) U := fun i j => A i.1 j.1 i.2 j.2

theorem flatten_upperTriangular (A : Mat (Matrix C C U) m n)
    (X : Mat (Matrix C C U) m t) (B : Mat (Matrix C C U) s t) :
    flatten (upperTriangular A X B) = (fromBlocks (flatten A) (flatten X) 0
      (flatten B)).submatrix (sumProductEquiv m s C) (sumProductEquiv n t C) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [flatten, upperTriangular, submatrix_apply, sumProductEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply]
  cases h : finSumFinEquiv.symm i <;> cases k : finSumFinEquiv.symm j <;>
    simp [h, k, flatten]

variable [Fintype C]

theorem flatten_mul (A : Mat (Matrix C C U) l m) (B : Mat (Matrix C C U) m n) :
    flatten (A * B) = flatten A * flatten B := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [flatten, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

variable (p : SylvesterRank U) (C) [DecidableEq C] [Nonempty C]

def amplification : SylvesterRank (Matrix C C U) where
  rank A := p.rankOf (flatten A) / Fintype.card C
  rank_nonneg _ := div_nonneg (p.rank_nonneg _) (by positivity)
  rank_zero a b := by
    have hz : flatten (0 : Mat (Matrix C C U) a b) = 0 := rfl
    rw [hz, rankOf]
    exact (congrArg (fun t : ℝ => t / Fintype.card C)
      (p.rank_zero (Fintype.card (Fin a × C)) (Fintype.card (Fin b × C)))).trans (zero_div _)
  rank_one := by
    have h : flatten (1 : Mat (Matrix C C U) 1 1) = 1 := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp [flatten, Matrix.one_apply, Subsingleton.elim i j]
    rw [h, p.rankOf_one, Fintype.card_prod, Fintype.card_fin, one_mul]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  rank_mul_le_left A B := by
    rw [flatten_mul]
    exact div_le_div_of_nonneg_right (p.rankOf_mul_le_left _ _) (by positivity)
  rank_mul_le_right A B := by
    rw [flatten_mul]
    exact div_le_div_of_nonneg_right (p.rankOf_mul_le_right _ _) (by positivity)
  rank_directSum A B := by
    change p.rankOf (flatten (upperTriangular A 0 B)) / _ = _
    rw [flatten_upperTriangular, p.rankOf_submatrix_equiv]
    have hz (a b : ℕ) : flatten (0 : Mat (Matrix C C U) a b) = 0 := rfl
    rw [hz, p.rankOf_fromBlocks_diagonal, add_div]
  le_rank_upperTriangular A X B := by
    rw [flatten_upperTriangular, p.rankOf_submatrix_equiv, ← add_div]
    exact div_le_div_of_nonneg_right (p.rankOf_le_fromBlocks _ _ _) (by positivity)

variable {C}

theorem scalarRank_amplification (A : Matrix C C U) :
    (p.amplification C).scalarRank A = p.rankOf A / Fintype.card C := by
  let e : Fin 1 × C ≃ C :=
    ⟨Prod.snd, fun j => (0, j), fun x => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  change p.rankOf (A.submatrix e e) / _ = _
  rw [p.rankOf_submatrix_equiv]

theorem amplification_faithful (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (A : Matrix C C U) (ha : (p.amplification C).scalarRank A = 0) : A = 0 := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [p.scalarRank_amplification, div_eq_zero_iff, or_iff_left hc] at ha
  let e := Fintype.equivFin C
  have he := hz _ (A.submatrix e.symm e.symm) ha
  exact Matrix.ext fun i j => by
    simpa using congrArg (fun M => M (e i) (e j)) he

theorem amplification_isUnit (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (A : Matrix C C U) (ha : (p.amplification C).scalarRank A = 1) : IsUnit A := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [p.scalarRank_amplification, div_eq_iff hc, one_mul] at ha
  let e := Fintype.equivFin C
  obtain ⟨B, hab, hba⟩ := isUnit_iff_exists.mp (hu _ (A.submatrix e.symm e.symm) ha)
  have he : (A.submatrix e.symm e.symm).submatrix e e = A := by
    ext
    simp
  refine isUnit_iff_exists.mpr ⟨B.submatrix e e, ?_, ?_⟩
  · rw [← he, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hab, Matrix.submatrix_one_equiv]
  · rw [← he, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hba, Matrix.submatrix_one_equiv]

end B0194.SylvesterRank
