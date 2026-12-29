module

public import B0177.Criteria
public import Mathlib.Logic.Relation

@[expose] public section

namespace B0177

open Matrix

universe u

structure FinMat (R : Type u) : Type (max 1 u) where
  rows : Type
  cols : Type
  [rowsFintype : Fintype rows]
  [colsFintype : Fintype cols]
  [rowsDecEq : DecidableEq rows]
  [colsDecEq : DecidableEq cols]
  mat : Matrix rows cols R

attribute [instance] FinMat.rowsFintype FinMat.colsFintype FinMat.rowsDecEq FinMat.colsDecEq

variable {R : Type u} [Ring R]

inductive MatrixStep : FinMat R → FinMat R → Prop
  | mul {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι]
      [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] (L : Matrix ι' ι R) (B : Matrix ι κ R)
      (C : Matrix κ κ' R) : MatrixStep ⟨ι, κ, B⟩ ⟨ι', κ', L * B * C⟩
  | erase {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι]
      [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] (A : Matrix ι κ R) (E : Matrix ι κ' R)
      (D : Matrix ι' κ' R) :
      MatrixStep ⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A E 0 D⟩ ⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A 0 0 D⟩

def MatrixLE (P Q : FinMat R) : Prop :=
  Relation.ReflTransGen MatrixStep Q P

namespace FinMat

def sum (P Q : FinMat R) : FinMat R :=
  ⟨P.rows ⊕ Q.rows, P.cols ⊕ Q.cols, fromBlocks P.mat 0 0 Q.mat⟩

def zero : FinMat R :=
  ⟨Empty, Empty, 0⟩

end FinMat

theorem submatrix_eq_one_mul_mul {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (B : Matrix ι κ R) (f : ι' → ι) (g : κ' → κ) :
    B.submatrix f g =
      (1 : Matrix ι ι R).submatrix f id * B * (1 : Matrix κ κ R).submatrix id g := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

namespace MatrixLE

theorem refl (P : FinMat R) : MatrixLE P P :=
  Relation.ReflTransGen.refl

theorem trans {P Q Z : FinMat R} (h₁ : MatrixLE P Q) (h₂ : MatrixLE Q Z) :
    MatrixLE P Z :=
  Relation.ReflTransGen.trans h₂ h₁

theorem of_step {P Q : FinMat R} (h : MatrixStep Q P) : MatrixLE P Q :=
  Relation.ReflTransGen.single h

theorem mul_le {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] (L : Matrix ι' ι R)
    (B : Matrix ι κ R) (C : Matrix κ κ' R) :
    MatrixLE (⟨ι', κ', L * B * C⟩ : FinMat R) ⟨ι, κ, B⟩ :=
  of_step (MatrixStep.mul L B C)

theorem submatrix_le (Q : FinMat R) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : ι → Q.rows) (g : κ → Q.cols) :
    MatrixLE (⟨ι, κ, Q.mat.submatrix f g⟩ : FinMat R) Q := by
  have h := mul_le ((1 : Matrix Q.rows Q.rows R).submatrix f id) Q.mat
    ((1 : Matrix Q.cols Q.cols R).submatrix id g)
  rwa [← submatrix_eq_one_mul_mul] at h

theorem of_eq_submatrix {P Q : FinMat R} (f : P.rows → Q.rows) (g : P.cols → Q.cols)
    (h : P.mat = Q.mat.submatrix f g) : MatrixLE P Q := by
  have key := submatrix_le Q f g
  rw [← h] at key
  exact key

theorem le_of_eq_submatrix_equiv {P Q : FinMat R} (f : P.rows ≃ Q.rows) (g : P.cols ≃ Q.cols)
    (h : P.mat = Q.mat.submatrix f g) : MatrixLE Q P := by
  refine of_eq_submatrix f.symm g.symm ?_
  rw [h, Matrix.submatrix_submatrix]
  simp

theorem erase_le {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] (A : Matrix ι κ R)
    (E : Matrix ι κ' R) (D : Matrix ι' κ' R) :
    MatrixLE (⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A 0 0 D⟩ : FinMat R)
      ⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A E 0 D⟩ :=
  of_step (MatrixStep.erase A E D)

theorem zero_le (P : FinMat R) : MatrixLE FinMat.zero P := by
  have h := mul_le (0 : Matrix Empty P.rows R) P.mat (0 : Matrix P.cols Empty R)
  have e : (0 : Matrix Empty P.rows R) * P.mat * (0 : Matrix P.cols Empty R) = 0 :=
    Matrix.ext fun i _ => i.elim
  rw [e] at h
  exact h

theorem sum_comm (P Q : FinMat R) : MatrixLE (P.sum Q) (Q.sum P) := by
  refine of_eq_submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) ?_
  ext (i | i) (j | j) <;> rfl

theorem sum_assoc (P Q Z : FinMat R) : MatrixLE ((P.sum Q).sum Z) (P.sum (Q.sum Z)) := by
  refine of_eq_submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) ?_
  ext ((i | i) | i) ((j | j) | j) <;> rfl

theorem sum_assoc' (P Q Z : FinMat R) : MatrixLE (P.sum (Q.sum Z)) ((P.sum Q).sum Z) := by
  refine of_eq_submatrix (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm ?_
  ext (i | i | i) (j | j | j) <;> rfl

theorem zero_sum (P : FinMat R) : MatrixLE (FinMat.zero.sum P) P := by
  refine of_eq_submatrix (fun i => Sum.elim (fun e => e.elim) id i)
    (fun j => Sum.elim (fun e => e.elim) id j) ?_
  ext (i | i) (j | j)
  · exact i.elim
  · exact i.elim
  · exact j.elim
  · rfl

theorem le_zero_sum (P : FinMat R) : MatrixLE P (FinMat.zero.sum P) := by
  refine of_eq_submatrix Sum.inr Sum.inr ?_
  rfl

theorem sum_le_sum_of_step {P Q : FinMat R} (h : MatrixStep Q P) (Z : FinMat R) :
    MatrixLE (P.sum Z) (Q.sum Z) := by
  cases h with
  | mul L B C =>
    have e : fromBlocks (L * B * C) 0 0 Z.mat =
        fromBlocks L 0 0 1 * fromBlocks B 0 0 Z.mat * fromBlocks C 0 0 1 := by
      simp [Matrix.fromBlocks_multiply]
    have h := mul_le (fromBlocks L 0 0 (1 : Matrix Z.rows Z.rows R)) (fromBlocks B 0 0 Z.mat)
      (fromBlocks C 0 0 (1 : Matrix Z.cols Z.cols R))
    rw [← e] at h
    exact h
  | @erase ι κ ι' κ' _ _ _ _ _ _ _ _ A E D =>
    have h₁ : MatrixLE
        (⟨(ι ⊕ ι') ⊕ Z.rows, (κ ⊕ κ') ⊕ Z.cols, fromBlocks (fromBlocks A 0 0 D) 0 0 Z.mat⟩ :
          FinMat R)
        ⟨ι ⊕ (ι' ⊕ Z.rows), κ ⊕ (κ' ⊕ Z.cols), fromBlocks A 0 0 (fromBlocks D 0 0 Z.mat)⟩ := by
      refine of_eq_submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) ?_
      ext ((i | i) | i) ((j | j) | j) <;> rfl
    have h₂ := erase_le A (Matrix.fromCols E (0 : Matrix ι Z.cols R))
      (fromBlocks D 0 0 Z.mat)
    have h₃ : MatrixLE
        (⟨ι ⊕ (ι' ⊕ Z.rows), κ ⊕ (κ' ⊕ Z.cols),
          fromBlocks A (Matrix.fromCols E 0) 0 (fromBlocks D 0 0 Z.mat)⟩ : FinMat R)
        ⟨(ι ⊕ ι') ⊕ Z.rows, (κ ⊕ κ') ⊕ Z.cols, fromBlocks (fromBlocks A E 0 D) 0 0 Z.mat⟩ := by
      refine of_eq_submatrix (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm ?_
      ext (i | i | i) (j | j | j) <;> rfl
    exact h₁.trans (h₂.trans h₃)

theorem sum_le_sum_right {P Q : FinMat R} (h : MatrixLE P Q) (Z : FinMat R) :
    MatrixLE (P.sum Z) (Q.sum Z) := by
  induction h with
  | refl => exact refl _
  | tail _ hs ih => exact (sum_le_sum_of_step hs Z).trans ih

theorem sum_le_sum_left {P Q : FinMat R} (h : MatrixLE P Q) (Z : FinMat R) :
    MatrixLE (Z.sum P) (Z.sum Q) :=
  (sum_comm Z P).trans ((sum_le_sum_right h Z).trans (sum_comm Q Z))

theorem sum_le_sum {P Q P' Q' : FinMat R} (h : MatrixLE P Q) (h' : MatrixLE P' Q') :
    MatrixLE (P.sum P') (Q.sum Q') :=
  (sum_le_sum_right h P').trans (sum_le_sum_left h' Q)

end MatrixLE

end B0177
