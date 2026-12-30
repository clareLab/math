module

public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

universe a b c d

variable {R : Type*} {ι : Type a} {κ : Type b} {μ : Type c} {ν : Type d} [Ring R]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (p : SylvesterRank R)

omit [Fintype ν] in
theorem mul_columnSelection {α β γ : Type*} [Fintype γ] [DecidableEq γ] (M : Matrix μ ν R)
    (f : γ → ν) (C : Matrix α μ R) (g : β → γ) :
    C * M.submatrix id f * (1 : Matrix γ γ R).submatrix id g =
      (C * M).submatrix id (fun j => f (g j)) := by
  let N := M.submatrix id f
  have hn : C * N * (1 : Matrix γ γ R).submatrix id g = (C * N).submatrix id g := by
    conv => lhs; lhs; rw [← Matrix.submatrix_id_id (C * N)]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  unfold N at hn
  rw [hn, Matrix.submatrix_mul C M id id _ Function.bijective_id,
    Matrix.submatrix_id_id]
  rfl

theorem rankOf_columns_le (M : Matrix μ ν R) (f : κ → ν) :
    p.rankOf (M.submatrix id f) ≤ p.rankOf M := by
  have he : M.submatrix id f = M * (1 : Matrix ν ν R).submatrix id f := by
    conv => rhs; lhs; rw [← Matrix.submatrix_id_id M]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  rw [he]
  exact p.rankOf_mul_le_left _ _

omit [Fintype ν] in
theorem rankOf_columnDifference (M : Matrix μ ν R) (B : Matrix μ μ R) (D : Matrix ι μ R)
    (A : Matrix ι κ R) (k : ℕ) (f : κ → ℕ → ν)
    (hd : ∀ i j t, t < k → (D * M) i (f j t) = A i j)
    (hb : ∀ i j t, t + 1 < k →
      (B * M) i (f j t) - (B * M) i (f j (t + 1)) = M i (f j t)) :
    k * p.rankOf A ≤ p.rankOf (M.submatrix id fun j : κ × Fin k => f j.1 j.2) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact p.rank_nonneg _
  | succ k ih =>
    let N := M.submatrix id fun j : κ × Fin (k + 1) => f j.1 j.2
    let L := M.submatrix id fun j : κ × Fin k => f j.1 j.2
    let X := (1 : Matrix (κ × Fin (k + 1)) (κ × Fin (k + 1)) R)
    let P := X.submatrix id (fun j : κ × Fin k => (j.1, j.2.castSucc)) -
      X.submatrix id (fun j : κ × Fin k => (j.1, j.2.succ))
    let Q := X.submatrix id (fun j => (j, (0 : Fin (k + 1))))
    have h₁ : B * N * P = L := by
      unfold P
      unfold X N
      rw [Matrix.mul_sub, mul_columnSelection, mul_columnSelection]
      exact Matrix.ext fun i j => hb i j.1 j.2 (by omega)
    have h₂ : D * N * P = 0 := by
      unfold P
      unfold X N
      rw [Matrix.mul_sub, mul_columnSelection, mul_columnSelection]
      refine Matrix.ext fun i j => ?_
      change (D * M) i (f j.1 j.2) - (D * M) i (f j.1 (j.2.val + 1)) = 0
      rw [hd _ _ _ (by omega), hd _ _ _ (by omega), sub_self]
    have h₃ : D * N * Q = A := by
      unfold Q
      unfold X N
      rw [mul_columnSelection]
      exact Matrix.ext fun i j => hd i j 0 (Nat.succ_pos k)
    have h₄ : fromRows B D * N * fromCols P Q = fromBlocks L (B * N * Q) 0 A := by
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.mul_fromCols,
        h₁, h₂, h₃, fromRows_fromCols_eq_fromBlocks]
    rw [Nat.cast_succ, add_mul, one_mul]
    have hi := ih (fun i j t ht => hd i j t (by omega)) (fun i j t ht => hb i j t (by omega))
    have h := p.rankOf_le_fromBlocks L (B * N * Q) A
    rw [← h₄] at h
    exact (add_le_add hi le_rfl).trans
      (h.trans ((p.rankOf_mul_le_left _ _).trans (p.rankOf_mul_le_right _ _)))

end B0194.SylvesterRank
