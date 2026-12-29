module

public import B0189.Pencil.Extension
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

section Blocks

variable {α : Type*} {l m n o l' m' n' o' : Type*}

theorem fromBlocks_sub [Sub α] (A : Matrix n l α) (B : Matrix n m α) (C : Matrix o l α)
    (D : Matrix o m α) (A' : Matrix n l α) (B' : Matrix n m α) (C' : Matrix o l α)
    (D' : Matrix o m α) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

end Blocks

section RankLemmas

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
  [DecidableEq n] [DecidableEq m'] [DecidableEq n']

omit [DecidableEq m] [DecidableEq m'] in
theorem rank_fromRows_ge (Δ : Matrix m n' ℂ) (D₂ : Matrix m' n' ℂ) (E₂ : Matrix n' m' ℂ)
    (hE : D₂ * E₂ * D₂ = D₂) (hΔ : Δ * E₂ * D₂ = 0) :
    Δ.rank + D₂.rank ≤ (Matrix.fromRows Δ D₂).rank := by
  have h : Matrix.fromRows Δ D₂ * Matrix.fromCols (1 - E₂ * D₂) (E₂ * D₂) =
      Matrix.fromBlocks Δ 0 0 D₂ := by
    rw [Matrix.fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hΔ, sub_zero]
    · rw [← Matrix.mul_assoc, hΔ]
    · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hE, sub_self]
    · rw [← Matrix.mul_assoc, hE]
  rw [← rank_fromBlocks_zero, ← h]
  exact Matrix.rank_mul_le_left _ _

omit [DecidableEq n] in
theorem rank_triangular_ge (D₁ : Matrix m n ℂ) (Δ : Matrix m n' ℂ) (D₂ : Matrix m' n' ℂ)
    (E₁ : Matrix n m ℂ) (E₂ : Matrix n' m' ℂ) (hE₁ : D₁ * E₁ * D₁ = D₁)
    (hE₂ : D₂ * E₂ * D₂ = D₂) (h₁ : D₁ * E₁ * Δ = 0) (h₂ : Δ * E₂ * D₂ = 0) :
    D₁.rank + (Δ.rank + D₂.rank) ≤ (Matrix.fromBlocks D₁ Δ 0 D₂).rank := by
  have hΔ' : (1 - D₁ * E₁) * Δ = Δ := by rw [Matrix.sub_mul, Matrix.one_mul, h₁, sub_zero]
  have hW : Matrix.fromBlocks (D₁ * E₁) 0 (Matrix.fromRows (1 - D₁ * E₁) 0)
      (Matrix.fromRows (0 : Matrix m m' ℂ) (1 : Matrix m' m' ℂ)) * Matrix.fromBlocks D₁ Δ 0 D₂ =
      Matrix.fromBlocks D₁ 0 0 (Matrix.fromRows Δ D₂) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.zero_mul, add_zero, hE₁]
    · rw [Matrix.zero_mul, add_zero, h₁]
    · rw [Matrix.mul_zero, add_zero, Matrix.fromRows_mul, one_sub_mul_mul_self hE₁,
        Matrix.zero_mul, Matrix.fromRows_zero]
    · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, hΔ', Matrix.zero_mul, Matrix.zero_mul,
        Matrix.one_mul]
      ext (i | i) j <;> simp
  have h₃ := rank_fromRows_ge Δ D₂ E₂ hE₂ h₂
  have h₄ := Matrix.rank_mul_le_right (Matrix.fromBlocks (D₁ * E₁) 0
    (Matrix.fromRows (1 - D₁ * E₁) 0) (Matrix.fromRows (0 : Matrix m m' ℂ) (1 : Matrix m' m' ℂ)))
    (Matrix.fromBlocks D₁ Δ 0 D₂)
  rw [hW, rank_fromBlocks_zero] at h₄
  omega

end RankLemmas

namespace PencilRank

variable {s : ℕ} (f : PencilRank s)

variable {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
  [DecidableEq n] [DecidableEq m'] [DecidableEq n']

theorem kernelPart_zero_right (D : Matrix m n ℂ) : f.kernelPart D (fun _ => 0) = 0 := by
  unfold kernelPart
  simp only [Matrix.mul_zero, Matrix.zero_mul]
  exact f.toFun_zero

theorem kernelPart_fromBlocks (D₁ : Matrix m n ℂ) (D₂ : Matrix m' n' ℂ)
    (N₁ : Fin s → Matrix m n ℂ) (N₂ : Fin s → Matrix m' n' ℂ) :
    f.kernelPart (Matrix.fromBlocks D₁ 0 0 D₂) (fun a => Matrix.fromBlocks (N₁ a) 0 0 (N₂ a)) =
      f.kernelPart D₁ N₁ + f.kernelPart D₂ N₂ := by
  have hE : Matrix.fromBlocks D₁ 0 0 D₂ *
      Matrix.fromBlocks (generalizedInverse D₁) 0 0 (generalizedInverse D₂) *
      Matrix.fromBlocks D₁ 0 0 D₂ = Matrix.fromBlocks D₁ 0 0 D₂ := by
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      mul_generalizedInverse_mul]
  rw [f.kernelPart_eq _ _ hE, kernelPart, kernelPart, ← f.add]
  congr 1
  funext a
  rw [← Matrix.fromBlocks_one, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_multiply, fromBlocks_sub, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, sub_zero]

theorem rankValue_fromBlocks (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix m' n' (SquareZeroAlgebra s)) :
    f.rankValue (Matrix.fromBlocks A 0 0 B) = f.rankValue A + f.rankValue B := by
  unfold rankValue
  have hlin : linMatrix (Matrix.fromBlocks A 0 0 B) =
      fun a => Matrix.fromBlocks (linMatrix A a) 0 0 (linMatrix B a) := by
    funext a
    rw [linMatrix_fromBlocks, linMatrix_zero, linMatrix_zero]
  rw [constMatrix_fromBlocks, constMatrix_zero, constMatrix_zero, hlin, rank_fromBlocks_zero,
    kernelPart_fromBlocks]
  push_cast
  ring

theorem rankValue_submatrix_equiv (A : Matrix m n (SquareZeroAlgebra s)) (e : m' ≃ m)
    (e' : n' ≃ n) : f.rankValue (A.submatrix e e') = f.rankValue A := by
  unfold rankValue
  rw [constMatrix_submatrix, Matrix.rank_submatrix]
  congr 2
  obtain ⟨D, hD⟩ : ∃ D, D = constMatrix A := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = linMatrix A := ⟨_, rfl⟩
  have hlin : linMatrix (A.submatrix e e') = fun a => (N a).submatrix e e' := by
    funext a
    rw [linMatrix_submatrix, hN]
  rw [hlin, ← hD, ← hN]
  have hE := mul_generalizedInverse_mul D
  have hE' : D.submatrix e e' * (generalizedInverse D).submatrix e' e * D.submatrix e e' =
      D.submatrix e e' := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hE]
  rw [f.kernelPart_eq _ _ hE', kernelPart]
  have h₁ : (1 : Matrix m' m' ℂ) - D.submatrix e e' * (generalizedInverse D).submatrix e' e =
      (1 - D * generalizedInverse D).submatrix e e := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv e]
    rfl
  have h₂ : (1 : Matrix n' n' ℂ) - (generalizedInverse D).submatrix e' e * D.submatrix e e' =
      (1 - generalizedInverse D * D).submatrix e' e' := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv e']
    rfl
  rw [← f.submatrix_equiv (fun a => (1 - D * generalizedInverse D) * N a *
    (1 - generalizedInverse D * D)) e e']
  congr 1
  funext a
  rw [h₁, h₂, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end PencilRank

end B0189.Pencil
