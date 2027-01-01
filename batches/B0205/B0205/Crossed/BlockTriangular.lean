module

public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix

def finSuccProdEquiv (k : ℕ) (α : Type*) : Fin (k + 1) × α ≃ α ⊕ (Fin k × α) where
  toFun x := Fin.cases (Sum.inl x.2) (fun l => Sum.inr (l, x.2)) x.1
  invFun y := Sum.elim (fun a => (0, a)) (fun x => (x.1.succ, x.2)) y
  left_inv := by
    rintro ⟨l, a⟩
    induction l using Fin.cases <;> simp
  right_inv := by
    rintro (a | ⟨l, a⟩) <;> simp

variable {R : Type*} [Ring R]

theorem le_rankOf_blockTriangular (s : SylvesterRank R) {m n : ℕ} (A : Mat R m n) :
    ∀ (k : ℕ) (M : Matrix (Fin k × Fin m) (Fin k × Fin n) R),
      (∀ l i j, M (l, i) (l, j) = A i j) → (∀ l l' i j, l' < l → M (l, i) (l', j) = 0) →
      k * s.rank A ≤ s.rankOf M := by
  intro k
  induction k with
  | zero =>
    intro M _ _
    rw [Nat.cast_zero, zero_mul]
    exact s.rank_nonneg _
  | succ k ih =>
    intro M hd hl
    let M' : Matrix (Fin k × Fin m) (Fin k × Fin n) R := fun x y =>
      M (x.1.succ, x.2) (y.1.succ, y.2)
    let Cb : Matrix (Fin m) (Fin k × Fin n) R := fun i y => M (0, i) (y.1.succ, y.2)
    have he : M.submatrix (finSuccProdEquiv k (Fin m)).symm (finSuccProdEquiv k (Fin n)).symm =
        fromBlocks A Cb 0 M' := by
      ext (i | ⟨l, i⟩) (j | ⟨l', j⟩)
      · simp [finSuccProdEquiv, hd]
      · rfl
      · simp [finSuccProdEquiv, hl _ _ _ _ (Fin.succ_pos l)]
      · rfl
    have h1 := s.rankOf_le_fromBlocks A Cb M'
    rw [← he, s.rankOf_submatrix_equiv, s.rankOf_fin] at h1
    have h2 := ih M' (fun l i j => hd l.succ i j)
      (fun l l' i j h => hl l.succ l'.succ i j (Fin.succ_lt_succ_iff.mpr h))
    rw [Nat.cast_succ]
    linarith

end B0205
