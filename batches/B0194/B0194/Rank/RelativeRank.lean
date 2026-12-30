module

public import B0194.Rank.PositivePrimitive

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

variable {R ι κ μ ν α β : Type*} [Ring R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype α] [Fintype β] (p : SylvesterRank R)

theorem rankOf_add_le_of_mul_zero (L : Matrix ι μ R) (Z : Matrix μ ν R) (U : Matrix ν κ R)
    (h : L * Z * U = 0) : p.rankOf (L * Z) + p.rankOf (Z * U) ≤ p.rankOf Z := by
  let P := fromRows (1 : Matrix μ μ R) L
  let Q := fromCols U (1 : Matrix ν ν R)
  have he : P * Z * Q = fromBlocks (Z * U) Z 0 (L * Z) := by
    unfold P Q
    rw [fromRows_mul, fromRows_mul, Matrix.one_mul, Matrix.mul_fromCols, Matrix.mul_fromCols,
      h, Matrix.mul_one, Matrix.mul_one, fromRows_fromCols_eq_fromBlocks]
  rw [add_comm]
  have hl := p.rankOf_le_fromBlocks (Z * U) Z (L * Z)
  rw [← he] at hl
  exact hl.trans ((p.rankOf_mul_le_left _ _).trans (p.rankOf_mul_le_right _ _))

theorem rankOf_le_fromCols (A : Matrix ι κ R) (B : Matrix ι μ R) :
    p.rankOf A ≤ p.rankOf (fromCols A B) := by
  have h := p.rankOf_mul_le_left (fromCols A B) (fromRows (1 : Matrix κ κ R) (0 : Matrix μ κ R))
  rwa [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h

theorem rankOf_le_fromRows (A : Matrix ι κ R) (B : Matrix μ κ R) :
    p.rankOf A ≤ p.rankOf (fromRows A B) := by
  have h := p.rankOf_mul_le_right (fromCols (1 : Matrix ι ι R) (0 : Matrix ι μ R)) (fromRows A B)
  rwa [fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at h

def relativeRank (A : Matrix ι κ R) (B : Matrix μ ν R) (M : Matrix μ κ R) : ℝ :=
  p.rankOf (fromBlocks B M 0 A) - p.rankOf B - p.rankOf A

theorem relativeRank_nonneg (A : Matrix ι κ R) (B : Matrix μ ν R) (M : Matrix μ κ R) :
    0 ≤ p.relativeRank A B M := by
  unfold relativeRank
  linarith [p.rankOf_le_fromBlocks B M A]

theorem relativeRank_zero (A : Matrix ι κ R) (B : Matrix μ ν R) :
    p.relativeRank A B 0 = 0 := by
  rw [relativeRank, rankOf_fromBlocks_diagonal]
  ring

theorem relativeRank_mul_right (A : Matrix ι κ R) (B : Matrix μ ν R) (M : Matrix μ κ R)
    (C : Matrix α β R) (P : Matrix κ β R) (Q : Matrix ι α R) (h : A * P = Q * C) :
    p.relativeRank C B (M * P) ≤ p.relativeRank A B M := by
  let Z := fromBlocks (fromBlocks B M 0 A) 0 0 C
  let L := fromCols (fromCols (0 : Matrix ι μ R) (1 : Matrix ι ι R)) (-Q)
  let U := fromRows (fromBlocks (1 : Matrix ν ν R) 0 0 P) (fromCols (0 : Matrix β ν R) 1)
  have hl : L * Z = fromCols (fromCols 0 A) (-(Q * C)) := by
    simp [L, Z, fromCols_mul_fromBlocks]
  have hz : L * Z * U = 0 := by
    rw [hl]
    unfold U
    rw [fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      Matrix.neg_mul, Matrix.mul_fromCols, h]
    ext i (j | j) <;> simp
  have ha : p.rankOf A ≤ p.rankOf (L * Z) := by
    rw [hl]
    refine le_trans ?_ (p.rankOf_le_fromCols _ _)
    rw [p.rankOf_fromCols_comm]
    exact p.rankOf_le_fromCols _ _
  have hb : p.rankOf (fromBlocks B (M * P) 0 C) ≤ p.rankOf (Z * U) := by
    let V := fromBlocks (fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι R)) 0 0
      (1 : Matrix α α R)
    have he : V * (Z * U) = fromBlocks B (M * P) 0 C := by
      simp only [V, Z, U, fromBlocks_mul_fromRows, fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
        fromCols_mul_fromBlocks, Matrix.mul_fromCols, fromRows_fromCols_eq_fromBlocks]
    rw [← he]
    exact p.rankOf_mul_le_right _ _
  have he := (add_le_add ha hb).trans (p.rankOf_add_le_of_mul_zero L Z U hz)
  unfold Z at he
  rw [rankOf_fromBlocks_diagonal] at he
  unfold relativeRank
  linarith

theorem relativeRank_mul_left (A : Matrix ι κ R) (B : Matrix μ ν R) (M : Matrix μ κ R)
    (D : Matrix α β R) (P : Matrix α μ R) (Q : Matrix β ν R) (h : P * B = D * Q) :
    p.relativeRank A D (P * M) ≤ p.relativeRank A B M := by
  let Z := fromBlocks D 0 0 (fromBlocks B M 0 A)
  let L := fromCols (fromRows (1 : Matrix α α R) (0 : Matrix ι α R))
    (fromBlocks P 0 0 (1 : Matrix ι ι R))
  let U := fromRows (-Q) (fromRows (1 : Matrix ν ν R) (0 : Matrix κ ν R))
  have hu : Z * U = fromRows (-(D * Q)) (fromRows B 0) := by
    simp [U, Z, fromBlocks_mul_fromRows]
  have hz : L * Z * U = 0 := by
    rw [Matrix.mul_assoc, hu]
    unfold L
    rw [fromCols_mul_fromRows, fromBlocks_mul_fromRows, fromRows_mul, h]
    ext (i | i) j <;> simp
  have hb : p.rankOf B ≤ p.rankOf (Z * U) := by
    let V := fromCols (0 : Matrix μ α R)
      (fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι R))
    have he : V * (Z * U) = B := by rw [hu]; simp [V, fromCols_mul_fromRows]
    rw [← he]
    exact p.rankOf_mul_le_right _ _
  have ha : p.rankOf (fromBlocks D (P * M) 0 A) ≤ p.rankOf (L * Z) := by
    let V := fromBlocks (1 : Matrix β β R) 0 0
      (fromRows (0 : Matrix ν κ R) (1 : Matrix κ κ R))
    have he : L * Z * V = fromBlocks D (P * M) 0 A := by
      simp only [V, Z, L, fromCols_mul_fromBlocks, fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
        fromBlocks_mul_fromRows, fromRows_mul]
      ext (i | i) (j | j) <;> rfl
    rw [← he]
    exact p.rankOf_mul_le_left _ _
  have he := (add_le_add ha hb).trans (p.rankOf_add_le_of_mul_zero L Z U hz)
  unfold Z at he
  rw [rankOf_fromBlocks_diagonal] at he
  unfold relativeRank
  linarith

end B0194.SylvesterRank
