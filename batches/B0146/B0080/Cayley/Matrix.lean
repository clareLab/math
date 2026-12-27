module

public import B0080.Rank.Quotient
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace B0080

open MonoidAlgebra Matrix

noncomputable section

section Selection

variable {R : Type*} [Semiring R] {X V : Type*} [DecidableEq V]

def selectionMatrix (κ : X → V) : Matrix X V R :=
  Matrix.of fun x a => if κ x = a then 1 else 0

theorem selectionMatrix_mul_transpose [Fintype V] [DecidableEq X] {κ : X → V}
    (hκ : Function.Injective κ) :
    selectionMatrix (R := R) κ * (selectionMatrix (R := R) κ).transpose = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, selectionMatrix, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · have h' : κ x ≠ κ y := fun h' => h (hκ h')
    simp [h, h']

theorem transpose_selectionMatrix_mul_single [Fintype X] [DecidableEq X] (κ : X → V) (x : X)
    {Y : Type*} [DecidableEq Y] (y : Y) (r : R) :
    (selectionMatrix (R := R) κ).transpose * Matrix.single x y r = Matrix.single (κ x) y r := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [Matrix.transpose_apply, selectionMatrix, Matrix.of_apply, Matrix.single_apply,
      true_and]
    by_cases h1 : κ x = a <;> by_cases h2 : y = c <;> simp [h1, h2]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

theorem single_mul_selectionMatrix [Fintype X] [DecidableEq X] (κ : X → V) {Y : Type*}
    [DecidableEq Y] (a : Y) (y : X) (r : R) :
    Matrix.single a y r * selectionMatrix (R := R) κ = Matrix.single a (κ y) r := by
  ext a' b
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp only [selectionMatrix, Matrix.of_apply, Matrix.single_apply, and_true]
    by_cases h1 : a = a' <;> by_cases h2 : κ y = b <;> simp [h1, h2]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem transpose_mul_single_mul [Fintype X] [DecidableEq X] (κ : X → V) (x y : X) (r : R) :
    (selectionMatrix (R := R) κ).transpose * Matrix.single x y r * selectionMatrix (R := R) κ =
      Matrix.single (κ x) (κ y) r := by
  rw [transpose_selectionMatrix_mul_single, single_mul_selectionMatrix]

end Selection

section Entries

variable {R : Type*} [Semiring R] {E I J : Type*} [Fintype E] [DecidableEq I] [DecidableEq J]

def entryMatrix (row : E → I) (col : E → J) (c : E → R) : Matrix I J R :=
  ∑ e, Matrix.single (row e) (col e) (c e)

omit [DecidableEq J] in
theorem transpose_mul_entryMatrix_mul {V : Type*} [DecidableEq V] [Fintype I]
    (κ : I → V) (row : E → I) (col : E → I) (c : E → R) :
    (selectionMatrix (R := R) κ).transpose * entryMatrix row col c * selectionMatrix (R := R) κ =
      entryMatrix (κ ∘ row) (κ ∘ col) c := by
  simp only [entryMatrix, Matrix.mul_sum, Matrix.sum_mul, transpose_mul_single_mul,
    Function.comp_apply]

theorem fromBlocks_entryMatrix (row : E → I) (col : E → J) (c c' : E → R) :
    Matrix.fromBlocks 0 (entryMatrix row col c) (entryMatrix col row c') 0 =
      entryMatrix (Sum.inl ∘ row) (Sum.inr ∘ col) c +
        entryMatrix (Sum.inr ∘ col) (Sum.inl ∘ row) c' := by
  ext (i | j) (i' | j') <;>
    simp [entryMatrix, Matrix.sum_apply, Matrix.single_apply]

end Entries

section GroupAlgebra

variable {k Q : Type*} [Field k] [Group Q] {E I J : Type*} [Fintype E] [DecidableEq I]
  [DecidableEq J]

theorem adjoint_entryMatrix (row : E → I) (col : E → J) (c : E → MonoidAlgebra k Q) :
    adjoint (entryMatrix row col c) = entryMatrix col row fun e => (c e).mapDomain (·⁻¹) := by
  refine Matrix.ext fun j i => ?_
  simp only [adjoint, entryMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.single_apply]
  rw [mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : row e = i ∧ col e = j
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, mapDomain_zero]

variable [Fintype Q] [Fintype I] [Fintype J]

theorem rank_regularMatrix_entryMatrix_add_adjoint {V : Type*} [Fintype V] [DecidableEq V]
    (κ : I ⊕ J → V) (hκ : Function.Injective κ) (row : E → I) (col : E → J)
    (c : E → MonoidAlgebra k Q) :
    (regularMatrix (entryMatrix (κ ∘ Sum.inl ∘ row) (κ ∘ Sum.inr ∘ col) c +
      entryMatrix (κ ∘ Sum.inr ∘ col) (κ ∘ Sum.inl ∘ row)
        fun e => (c e).mapDomain (·⁻¹))).rank =
      2 * (regularMatrix (entryMatrix row col c)).rank := by
  rw [← transpose_mul_entryMatrix_mul, ← transpose_mul_entryMatrix_mul, ← Matrix.add_mul,
    ← Matrix.mul_add, ← fromBlocks_entryMatrix, ← adjoint_entryMatrix,
    rank_regularMatrix_mul_mul _ _ (selectionMatrix_mul_transpose hκ),
    rank_regularMatrix_fromBlocks_zero_diagonal, rank_regularMatrix_adjoint, two_mul]

theorem rank_regularMatrix_schur {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (M : Matrix I J (MonoidAlgebra k Q)) (U : Matrix I E₀ (MonoidAlgebra k Q))
    (W : Matrix E₀ J (MonoidAlgebra k Q)) (h : M + U * W = 0) :
    (regularMatrix (Matrix.fromBlocks 0 U W 1)).rank =
      (regularMatrix M).rank + Fintype.card E₀ * Fintype.card Q := by
  classical
  set X₁ : Matrix (I ⊕ E₀) (I ⊕ E₀) (MonoidAlgebra k Q) := Matrix.fromBlocks 1 U 0 1
  set X₁' : Matrix (I ⊕ E₀) (I ⊕ E₀) (MonoidAlgebra k Q) := Matrix.fromBlocks 1 (-U) 0 1
  set X₂ : Matrix (J ⊕ E₀) (J ⊕ E₀) (MonoidAlgebra k Q) := Matrix.fromBlocks 1 0 W 1
  set X₂' : Matrix (J ⊕ E₀) (J ⊕ E₀) (MonoidAlgebra k Q) := Matrix.fromBlocks 1 0 (-W) 1
  set Y : Matrix (I ⊕ E₀) (J ⊕ E₀) (MonoidAlgebra k Q) := Matrix.fromBlocks M 0 0 1
  have e : Matrix.fromBlocks 0 U W 1 = X₁ * Y * X₂ := by
    simp only [X₁, Y, X₂, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [h]
  have h₁ : X₁' * X₁ = 1 := by
    simp only [X₁', X₁, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, add_neg_cancel, Matrix.fromBlocks_one]
  have h₂ : X₂ * X₂' = 1 := by
    simp only [X₂', X₂, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, add_neg_cancel, Matrix.fromBlocks_one]
  rw [e, rank_regularMatrix_mul_right h₂, rank_regularMatrix_mul_left h₁,
    rank_regularMatrix_fromBlocks_zero_zero, rank_regularMatrix_one]

omit [DecidableEq J] in
theorem rank_regularMatrix_diagonal_mul (τ : Q) (A : Matrix I J (MonoidAlgebra k Q)) :
    (regularMatrix ((Matrix.diagonal fun _ : I => single τ (1 : k)) * A)).rank =
      (regularMatrix A).rank := by
  refine rank_regularMatrix_mul_left (X' := Matrix.diagonal fun _ => single τ⁻¹ (1 : k)) ?_ A
  rw [Matrix.diagonal_mul_diagonal, single_mul_single, inv_mul_cancel, one_mul, ← one_def,
    Matrix.diagonal_one]

end GroupAlgebra

end

end B0080
