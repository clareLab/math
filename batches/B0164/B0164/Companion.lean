module

public import B0164.Factor

@[expose] public section

namespace B0164

variable {F : Type*} [Field F]

def cubicCompanionMatrix : Matrix (Fin 3) (Fin 3) F := !![0, 0, 1; 1, 0, 0; 0, 1, 1]

theorem isUnit_cubicCompanionMatrix :
    IsUnit (cubicCompanionMatrix : Matrix (Fin 3) (Fin 3) F) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  norm_num [cubicCompanionMatrix]

theorem isUnit_cubicCompanionMatrix_sub_one :
    IsUnit ((cubicCompanionMatrix : Matrix (Fin 3) (Fin 3) F) - 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  norm_num [cubicCompanionMatrix, Matrix.one_apply]

theorem isUnit_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {P : Matrix m m F} {S : Matrix n n F} (hP : IsUnit P) (hS : IsUnit S) :
    IsUnit (Matrix.fromBlocks P 0 0 S) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hP hS ⊢
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact hP.mul hS

theorem fromBlocks_zero_sub_one {m n : Type*} [DecidableEq m] [DecidableEq n] (P : Matrix m m F)
    (S : Matrix n n F) : Matrix.fromBlocks P 0 0 S - 1 = Matrix.fromBlocks (P - 1) 0 0 (S - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem exists_isUnit_and_isUnit_sub_one (r : ℕ) (hr : 1 ≤ r)
    (h : 2 ≤ r ∨ ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    ∃ G : Matrix (Fin r) (Fin r) F, IsUnit G ∧ IsUnit (G - 1) := by
  by_cases h2 : 2 ≤ r
  · rcases Nat.even_or_odd r with he | ho
    · obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := ⟨r / 2, by rcases he with ⟨t, ht⟩; omega⟩
      exact ⟨companionSum₂ s, isUnit_companionSum₂ s, isUnit_companionSum₂_sub_one s⟩
    · obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s + 3 := ⟨(r - 3) / 2, by rcases ho with ⟨t, ht⟩; omega⟩
      refine ⟨Matrix.reindexAlgEquiv F F finSumFinEquiv
        (Matrix.fromBlocks (companionSum₂ s) 0 0 cubicCompanionMatrix),
        (isUnit_fromBlocks_zero (isUnit_companionSum₂ s) isUnit_cubicCompanionMatrix).map
          (Matrix.reindexAlgEquiv F F finSumFinEquiv), ?_⟩
      rw [← map_one (Matrix.reindexAlgEquiv F F finSumFinEquiv), ← map_sub,
        fromBlocks_zero_sub_one]
      exact (isUnit_fromBlocks_zero (isUnit_companionSum₂_sub_one s)
        isUnit_cubicCompanionMatrix_sub_one).map (Matrix.reindexAlgEquiv F F finSumFinEquiv)
  · obtain rfl : r = 1 := by omega
    obtain ⟨a, ha0, ha1⟩ := h.resolve_left h2
    refine ⟨Matrix.of fun _ _ => a, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
      exact Ne.isUnit ha0
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]
      exact Ne.isUnit (sub_ne_zero.mpr ha1)

end B0164
