module

public import B0177.Rank.Index
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0177

open Matrix

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R)
variable {μ μ' ν κ κ' : Type*} [Fintype μ] [Fintype μ'] [Fintype ν] [Fintype κ] [Fintype κ']
  [DecidableEq μ] [DecidableEq μ'] [DecidableEq ν] [DecidableEq κ] [DecidableEq κ']

theorem rankOn_fromBlocks_witness (A : Matrix μ ν R) (B : Matrix μ κ R) (A' : Matrix μ' ν R)
    (B' : Matrix μ' κ' R) (C : Matrix κ' ν R) (F : Matrix κ' κ R) (D : Matrix μ' μ R)
    (h₁ : A' + B' * C = D * A) (h₂ : B' * F = D * B) :
    r.rankOn (fromBlocks (fromCols A B) 0 (fromCols A' 0) B') =
      r.rankOn (fromCols A B) + r.rankOn B' := by
  have hY : fromCols A' 0 - D * fromCols A B + B' * fromCols C F = 0 := by
    rw [mul_fromCols, mul_fromCols]
    ext i (j | j)
    · have h := congrFun (congrFun h₁ i) j
      simp only [Matrix.add_apply] at h
      simp only [Matrix.sub_apply, Matrix.add_apply, fromCols_apply_inl, Matrix.zero_apply]
      rw [← h]
      abel
    · have h := congrFun (congrFun h₂ i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, fromCols_apply_inr, Matrix.zero_apply]
      rw [h]
      abel
  have hPMQ : fromBlocks 1 0 (-D) 1 * fromBlocks (fromCols A B) 0 (fromCols A' 0) B' *
      fromBlocks 1 0 (fromCols C F) 1 = fromBlocks (fromCols A B) 0 0 B' := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.2 ⟨by simp, by simp, ?_, by simp⟩
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.neg_mul]
    calc _ = fromCols A' 0 - D * fromCols A B + B' * fromCols C F := by abel
      _ = 0 := hY
  rw [← r.rankOn_fromBlocks_zero, ← hPMQ]
  refine (r.rankOn_mul_of_isUnit _ _ _ (fromBlocks 1 0 D 1) (fromBlocks 1 0 (-fromCols C F) 1)
    ?_ ?_).symm
  · rw [fromBlocks_multiply]
    simp
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      add_neg_cancel, fromBlocks_one]

omit [DecidableEq μ] [DecidableEq μ'] [DecidableEq ν] [DecidableEq κ] [DecidableEq κ'] in
theorem le_rankOn_fromBlocks_witness (A : Matrix μ ν R) (B : Matrix μ κ R) (A' : Matrix μ' ν R)
    (B' : Matrix μ' κ' R) :
    r.rankOn B + r.rankOn (fromCols A' B') ≤
      r.rankOn (fromBlocks (fromCols A B) 0 (fromCols A' 0) B') := by
  have h : (fromBlocks (fromCols A B) 0 (fromCols A' 0) B').submatrix (Equiv.refl _)
      ((Equiv.sumAssoc κ ν κ').symm.trans (Equiv.sumCongr (Equiv.sumComm κ ν) (Equiv.refl κ'))) =
      fromBlocks B (fromCols A 0) 0 (fromCols A' B') := by
    ext (i | i) (j | j | j) <;> simp
  rw [← r.rankOn_submatrix_equiv _ (Equiv.refl _)
    ((Equiv.sumAssoc κ ν κ').symm.trans (Equiv.sumCongr (Equiv.sumComm κ ν) (Equiv.refl κ'))), h]
  exact r.le_rankOn_fromBlocks _ _ _

theorem rankOn_fromCols_add_le (A : Matrix μ ν R) (B : Matrix μ κ R) (A' : Matrix μ' ν R)
    (B' : Matrix μ' κ' R) (C : Matrix κ' ν R) (F : Matrix κ' κ R) (D : Matrix μ' μ R)
    (h₁ : A' + B' * C = D * A) (h₂ : B' * F = D * B) :
    r.rankOn (fromCols A' B') + r.rankOn B ≤ r.rankOn (fromCols A B) + r.rankOn B' := by
  have h := r.le_rankOn_fromBlocks_witness A B A' B'
  rw [r.rankOn_fromBlocks_witness A B A' B' C F D h₁ h₂] at h
  linarith

noncomputable def positivePrimitiveDim (A : Matrix μ ν R) (B : Matrix μ κ R) : ℝ :=
  Fintype.card ν - r.rankOn (fromCols A B) + r.rankOn B

theorem positivePrimitiveDim_le (A : Matrix μ ν R) (B : Matrix μ κ R) (A' : Matrix μ' ν R)
    (B' : Matrix μ' κ' R) (C : Matrix κ' ν R) (F : Matrix κ' κ R) (D : Matrix μ' μ R)
    (h₁ : A' + B' * C = D * A) (h₂ : B' * F = D * B) :
    r.positivePrimitiveDim A B ≤ r.positivePrimitiveDim A' B' := by
  have h := r.rankOn_fromCols_add_le A B A' B' C F D h₁ h₂
  unfold positivePrimitiveDim
  linarith

end SylvesterRank

end B0177
