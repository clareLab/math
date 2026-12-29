module

public import B0189.Haemers.RegularMinimum

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.Pencil

variable {G : Graph} {n k : ℕ} {R : Type} [Ring R]

theorem rank_schur_complement (ρ : SylvesterMatrixRank R)
    (M : B0177.RM R n n) (f : Fin k → Fin n) (hf : M.submatrix f f = 1) :
    (k : ℝ) + ρ.rank (M - M.submatrix id f * M.submatrix f id) ≤ ρ.rank M := by
  let A := M.submatrix f id
  let B := M.submatrix id f
  let L : B0177.RM R k k := 1
  let D : B0177.RM R n n := 1
  let g : Fin k ⊕ Fin n → Fin n := Sum.elim f id
  have he : M.submatrix g g = fromBlocks L A B M := by
    have h : M.submatrix g g = fromBlocks (M.submatrix f f) A B M := by
      ext (i | i) (j | j) <;> rfl
    rwa [hf] at h
  have ht : fromBlocks L 0 (-B) D * M.submatrix g g =
      fromBlocks L A 0 (M - B * A) := by
    rw [he, fromBlocks_multiply]
    simp [L, D, sub_eq_add_neg, add_comm]
  have h := (rankOf_le_fromBlocks (ofRank ρ) L (M - B * A) A).trans
    (ht ▸ rankOf_mul_le_right (ofRank ρ) (fromBlocks L 0 (-B) D) (M.submatrix g g))
  have hl := h.trans (rankOf_submatrix_le (ofRank ρ) M g g)
  have hk : rankOf (ofRank ρ) L = k := by
    rw [rankOf_fin]
    exact (sylvesterRank ρ).rank_one_eq k
  rw [hk, rankOf_fin, rankOf_fin] at hl
  exact hl

theorem independent_submatrix (M : B0177.RM R G.n G.n)
    (hd : ∀ i, M i i = 1) (hz : ∀ i j, ¬ G.rel i j → M i j = 0)
    (f : Fin k → Fin G.n) (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j)) :
    M.submatrix f f = 1 := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  split
  · subst j
    exact hd _
  · exact hz _ _ (hf i j ‹_›)

theorem independent_factorization (ρ : SylvesterMatrixRank R)
    (hρ : ∀ {m n} (A : B0177.RM R m n), ρ.rank A = 0 → A = 0)
    (M : B0177.RM R G.n G.n)
    (hd : ∀ i, M i i = 1) (hz : ∀ i j, ¬ G.rel i j → M i j = 0)
    (f : Fin k → Fin G.n) (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j))
    (hr : ρ.rank M ≤ k) :
    M = M.submatrix id f * M.submatrix f id := by
  have h := rank_schur_complement ρ M f (independent_submatrix M hd hz f hf)
  apply sub_eq_zero.mp
  apply hρ
  exact le_antisymm (by linarith) (rank_nonneg ρ _)

theorem independent_le_rate (hg : 0 < G.n) (f : Fin k → Fin G.n)
    (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j)) :
    (k : ℝ) ≤ fittingRate G Set.univ := by
  obtain ⟨R, _, _, ρ, M, _, _, hd, hz, he⟩ := (regularMinimum G hg).1
  rw [he]
  have h := (sylvesterRank ρ).rank_submatrix_le M f f
  rw [independent_submatrix M hd hz f hf, B0177.SylvesterRank.rank_one_eq] at h
  exact h

end B0189.FittingPencil

end
