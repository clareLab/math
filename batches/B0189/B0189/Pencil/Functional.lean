module

public import B0189.Pencil.Degeneration
public import B0189.Pencil.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0189.Pencil

open Matrix Polynomial LinearPencil

theorem matrix_eq_of_isEmpty {m n : Type*} [IsEmpty m] (A B : Matrix m n ℂ) : A = B :=
  Matrix.ext fun i => isEmptyElim i

theorem degenerates_transpose {s : ℕ} {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix m' n' ℂ} (h : Degenerates P Q) :
    Degenerates (fun a => (P a)ᵀ) (fun a => (Q a)ᵀ) := by
  obtain ⟨h, U, V, R, hR⟩ := h
  refine ⟨h, Vᵀ, Uᵀ, fun a => (R a)ᵀ, fun a => ?_⟩
  have e := congrArg Matrix.transpose (hR a)
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_add] at e
  have e' : Vᵀ * ((P a)ᵀ.map Polynomial.C * Uᵀ) =
      (Polynomial.X : ℂ[X]) ^ h • ((Q a)ᵀ.map Polynomial.C + (Polynomial.X : ℂ[X]) • (R a)ᵀ) := e
  show Vᵀ * (P a)ᵀ.map Polynomial.C * Uᵀ = _
  rw [Matrix.mul_assoc]
  exact e'

structure PencilRank (s : ℕ) where
  toFun : {m n : Type} → [Fintype m] → [Fintype n] → (Fin s → Matrix m n ℂ) → ℝ
  mono : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix m' n' ℂ}, Degenerates P Q → toFun Q ≤ toFun P
  add : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (P : Fin s → Matrix m n ℂ) (Q : Fin s → Matrix m' n' ℂ),
    toFun (fun a => Matrix.fromBlocks (P a) 0 0 (Q a)) = toFun P + toFun Q

def emptyPencil (s : ℕ) : Fin s → Matrix (Fin 0) (Fin 0) ℂ := fun _ => 0

def rowPencil (s : ℕ) : Fin s → Matrix (Fin 1) (Fin s) ℂ :=
  fun a => Matrix.of fun _ b => if a = b then 1 else 0

def colPencil (s : ℕ) : Fin s → Matrix (Fin s) (Fin 1) ℂ := fun a => (rowPencil s a)ᵀ

namespace PencilRank

variable {s : ℕ} (f : PencilRank s) {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m']
  [Fintype n']

theorem restrict_le (P : Fin s → Matrix m n ℂ) (U : Matrix m' m ℂ) (V : Matrix n n' ℂ) :
    f.toFun (fun a => U * P a * V) ≤ f.toFun P :=
  f.mono (degenerates_of_eq U V fun _ => rfl)

theorem submatrix_le (P : Fin s → Matrix m n ℂ) (g : m' → m) (h : n' → n) :
    f.toFun (fun a => (P a).submatrix g h) ≤ f.toFun P :=
  f.mono (degenerates_submatrix P g h)

theorem submatrix_equiv (P : Fin s → Matrix m n ℂ) (e : m' ≃ m) (e' : n' ≃ n) :
    f.toFun (fun a => (P a).submatrix e e') = f.toFun P := by
  refine le_antisymm (f.submatrix_le P e e') ?_
  have h := f.submatrix_le (fun a => (P a).submatrix e e') e.symm e'.symm
  simpa [Matrix.submatrix_submatrix] using h

theorem toFun_empty : f.toFun (emptyPencil s) = 0 := by
  have h := f.add (emptyPencil s) (emptyPencil s)
  have h₁ : f.toFun (fun a => Matrix.fromBlocks (emptyPencil s a) 0 0 (emptyPencil s a)) ≤
      f.toFun (emptyPencil s) :=
    f.mono (degenerates_of_eq 0 0 fun _ => matrix_eq_of_isEmpty _ _)
  have h₂ : f.toFun (emptyPencil s) ≤
      f.toFun (fun a => Matrix.fromBlocks (emptyPencil s a) 0 0 (emptyPencil s a)) :=
    f.mono (degenerates_of_eq 0 0 fun _ => matrix_eq_of_isEmpty _ _)
  linarith

theorem toFun_zero : f.toFun (fun _ => (0 : Matrix m n ℂ)) = 0 := by
  refine le_antisymm ?_ ?_
  · have h : f.toFun (fun _ => (0 : Matrix m n ℂ)) ≤ f.toFun (emptyPencil s) :=
      f.mono (degenerates_of_eq (0 : Matrix m (Fin 0) ℂ) (0 : Matrix (Fin 0) n ℂ) fun _ => by
        simp)
    rwa [toFun_empty] at h
  · have h : f.toFun (emptyPencil s) ≤ f.toFun (fun _ => (0 : Matrix m n ℂ)) :=
      f.mono (degenerates_of_eq (0 : Matrix (Fin 0) m ℂ) (0 : Matrix n (Fin 0) ℂ) fun _ =>
        matrix_eq_of_isEmpty _ _)
    rwa [toFun_empty] at h

theorem nonneg (P : Fin s → Matrix m n ℂ) : 0 ≤ f.toFun P := by
  have h : f.toFun (fun _ => (0 : Matrix m n ℂ)) ≤ f.toFun P :=
    f.mono (degenerates_of_eq (0 : Matrix m m ℂ) (0 : Matrix n n ℂ) fun _ => by simp)
  rwa [toFun_zero] at h

theorem le_triangular (P₁ : Fin s → Matrix m n ℂ) (P₂ : Fin s → Matrix m n' ℂ)
    (P₃ : Fin s → Matrix m' n' ℂ) :
    f.toFun P₁ + f.toFun P₃ ≤ f.toFun (fun a => Matrix.fromBlocks (P₁ a) (P₂ a) 0 (P₃ a)) := by
  classical
  rw [← f.add]
  exact f.mono (degenerates_triangular P₁ P₂ P₃)

theorem add_le (P Q : Fin s → Matrix m n ℂ) :
    f.toFun (fun a => P a + Q a) ≤ f.toFun P + f.toFun Q := by
  classical
  rw [← f.add]
  refine f.mono (degenerates_of_eq (Matrix.fromCols 1 1) (Matrix.fromRows 1 1) fun a => ?_)
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp

theorem row_le (p : Fin s → Matrix (Fin 1) n ℂ) : f.toFun p ≤ f.toFun (rowPencil s) := by
  classical
  refine f.mono (degenerates_of_eq 1 (Matrix.of fun b j => p b 0 j) fun a => ?_)
  ext i j
  rw [Fin.fin_one_eq_zero i]
  simp [rowPencil, Matrix.mul_apply]

theorem le_rows_fin (r : ℕ) : ∀ {n : Type} [Fintype n] (P : Fin s → Matrix (Fin r) n ℂ),
    f.toFun P ≤ r * f.toFun (rowPencil s) := by
  induction r with
  | zero =>
    intro n _ P
    have h : f.toFun P ≤ f.toFun (emptyPencil s) :=
      f.mono (degenerates_of_eq (0 : Matrix (Fin 0) (Fin 0) ℂ) (0 : Matrix (Fin 0) n ℂ)
        fun _ => matrix_eq_of_isEmpty _ _)
    rw [toFun_empty] at h
    simpa using h
  | succ r ih =>
    intro n _ P
    classical
    have e : f.toFun P = f.toFun (fun a => (P a).submatrix finSumFinEquiv (Equiv.refl n)) :=
      (f.submatrix_equiv P finSumFinEquiv (Equiv.refl n)).symm
    have hrows : (fun a => (P a).submatrix finSumFinEquiv (Equiv.refl n)) = fun a =>
        Matrix.fromBlocks ((P a).submatrix (Fin.castAdd 1) id) 0 0
          ((P a).submatrix (Fin.natAdd r) id) * Matrix.fromRows (1 : Matrix n n ℂ) 1 := by
      funext a
      rw [Matrix.fromBlocks_mul_fromRows]
      ext (i | i) j <;> simp
    have h₁ := f.restrict_le (fun a => Matrix.fromBlocks ((P a).submatrix (Fin.castAdd 1) id) 0 0
      ((P a).submatrix (Fin.natAdd r) id)) (1 : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℂ)
      (Matrix.fromRows (1 : Matrix n n ℂ) 1)
    simp only [Matrix.one_mul] at h₁
    rw [f.add] at h₁
    have h₂ := ih (fun a => (P a).submatrix (Fin.castAdd 1) id)
    have h₃ := f.row_le (fun a => (P a).submatrix (Fin.natAdd r) id)
    rw [e, hrows]
    push_cast
    have e₂ : ((r : ℝ) + 1) * f.toFun (rowPencil s) =
        r * f.toFun (rowPencil s) + f.toFun (rowPencil s) := by ring
    linarith

theorem le_card_mul (P : Fin s → Matrix m n ℂ) :
    f.toFun P ≤ Fintype.card m * f.toFun (rowPencil s) := by
  rw [← f.submatrix_equiv P (Fintype.equivFin m).symm (Equiv.refl n)]
  exact f.le_rows_fin _ _

theorem le_rank_mul (G : Matrix m' m ℂ) (P : Fin s → Matrix m n ℂ) :
    f.toFun (fun a => G * P a) ≤ G.rank * f.toFun (rowPencil s) := by
  classical
  obtain ⟨Y, B, hG⟩ := exists_mul_eq_of_rank G
  have e : (fun a => G * P a) = fun a => Y * (B * P a) * (1 : Matrix n n ℂ) := by
    funext a
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← hG]
  rw [e]
  refine (f.restrict_le _ Y 1).trans ((f.le_card_mul _).trans_eq ?_)
  rw [Fintype.card_fin]

def transpose : PencilRank s where
  toFun P := f.toFun (fun a => (P a)ᵀ)
  mono h := f.mono (degenerates_transpose h)
  add P Q := by
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    exact f.add _ _

theorem transpose_toFun (P : Fin s → Matrix m n ℂ) :
    f.transpose.toFun P = f.toFun (fun a => (P a)ᵀ) := rfl

theorem transpose_rowPencil : f.transpose.toFun (rowPencil s) = f.toFun (colPencil s) := rfl

theorem transpose_colPencil : f.transpose.toFun (colPencil s) = f.toFun (rowPencil s) := by
  rw [transpose_toFun]
  rfl

theorem le_mul_rank (P : Fin s → Matrix m n ℂ) (H : Matrix n n' ℂ) :
    f.toFun (fun a => P a * H) ≤ H.rank * f.toFun (colPencil s) := by
  have h := f.transpose.le_rank_mul Hᵀ (fun a => (P a)ᵀ)
  rw [Matrix.rank_transpose, transpose_rowPencil, transpose_toFun] at h
  have e : (fun a => (Hᵀ * (P a)ᵀ)ᵀ) = fun a => P a * H := by
    funext a
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rwa [e] at h

end PencilRank

end B0189.Pencil
