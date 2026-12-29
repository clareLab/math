module

public import B0177.Realization.FieldMatrix
public import B0177.Comparison.PowerSeries
public import B0177.Rank.Corner

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

section Comp

variable (T : Type)

def sumProdEquiv (m s : ℕ) : Fin (m + s) × T ≃ (Fin m × T) ⊕ (Fin s × T) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl T)).trans (Equiv.sumProdDistrib _ _ _)

theorem comp_upperTriangular {m n s t : ℕ} (A : RM (Matrix T T R) m n)
    (C : RM (Matrix T T R) m t) (B : RM (Matrix T T R) s t) :
    Matrix.comp _ _ T T R (upperTriangular A C B) =
      (fromBlocks (Matrix.comp _ _ T T R A) (Matrix.comp _ _ T T R C) 0
        (Matrix.comp _ _ T T R B)).submatrix (sumProdEquiv T m s) (sumProdEquiv T n t) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [upperTriangular, sumProdEquiv, Matrix.comp_apply]

theorem comp_one_eq [DecidableEq T] (n : ℕ) :
    Matrix.comp _ _ T T R (1 : RM (Matrix T T R) n n) = 1 :=
  Matrix.comp_one

theorem comp_zero_eq (m n : ℕ) : Matrix.comp _ _ T T R (0 : RM (Matrix T T R) m n) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.comp_apply]

end Comp

namespace SylvesterRank

def matrixRing (r : SylvesterRank R) (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    SylvesterRank (Matrix T T R) where
  rank X := r.rankOn (Matrix.comp _ _ T T R X) / Fintype.card T
  rank_nonneg X := div_nonneg (r.rankOn_nonneg _) (Nat.cast_nonneg _)
  rank_zero m n := by rw [comp_zero_eq, r.rankOn_zero, zero_div]
  rank_one := by
    rw [comp_one_eq, r.rankOn_one, Fintype.card_prod, Fintype.card_fin, one_mul,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rank_mul_le_left A B := by
    rw [comp_mul]
    exact div_le_div_of_nonneg_right (r.rankOn_mul_le_left _ _) (Nat.cast_nonneg _)
  rank_mul_le_right A B := by
    rw [comp_mul]
    exact div_le_div_of_nonneg_right (r.rankOn_mul_le_right _ _) (Nat.cast_nonneg _)
  rank_directSum A B := by
    rw [show directSum A B = upperTriangular A 0 B from rfl, comp_upperTriangular,
      r.rankOn_submatrix_equiv, comp_zero_eq, r.rankOn_fromBlocks_zero, add_div]
  le_rank_upperTriangular A C B := by
    rw [comp_upperTriangular, r.rankOn_submatrix_equiv, ← add_div]
    exact div_le_div_of_nonneg_right (r.le_rankOn_fromBlocks _ _ _) (Nat.cast_nonneg _)

theorem matrixRing_rank (r : SylvesterRank R) (T : Type) [Fintype T] [DecidableEq T]
    [Nonempty T] {m n : ℕ} (X : RM (Matrix T T R) m n) :
    (r.matrixRing T).rank X = r.rankOn (Matrix.comp _ _ T T R X) / Fintype.card T := rfl

def convexComb (s₁ s₂ : SylvesterRank R) (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1) :
    SylvesterRank R where
  rank X := c * s₁.rank X + (1 - c) * s₂.rank X
  rank_nonneg X := add_nonneg (mul_nonneg h₀ (s₁.rank_nonneg X))
    (mul_nonneg (by linarith) (s₂.rank_nonneg X))
  rank_zero m n := by rw [s₁.rank_zero, s₂.rank_zero]; ring
  rank_one := by rw [s₁.rank_one, s₂.rank_one]; ring
  rank_mul_le_left A B := add_le_add (mul_le_mul_of_nonneg_left (s₁.rank_mul_le_left A B) h₀)
    (mul_le_mul_of_nonneg_left (s₂.rank_mul_le_left A B) (by linarith))
  rank_mul_le_right A B := add_le_add (mul_le_mul_of_nonneg_left (s₁.rank_mul_le_right A B) h₀)
    (mul_le_mul_of_nonneg_left (s₂.rank_mul_le_right A B) (by linarith))
  rank_directSum A B := by rw [s₁.rank_directSum, s₂.rank_directSum]; ring
  le_rank_upperTriangular A C B := by
    have e₁ := mul_le_mul_of_nonneg_left (s₁.le_rank_upperTriangular A C B) h₀
    have e₂ := mul_le_mul_of_nonneg_left (s₂.le_rank_upperTriangular A C B)
      (show 0 ≤ 1 - c by linarith)
    linarith

theorem convexComb_rank (s₁ s₂ : SylvesterRank R) (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1)
    {m n : ℕ} (X : RM R m n) :
    (convexComb s₁ s₂ c h₀ h₁).rank X = c * s₁.rank X + (1 - c) * s₂.rank X := rfl

theorem rankOf_nonneg (r : SylvesterRank R) (a : R) : 0 ≤ r.rankOf a := r.rank_nonneg _

theorem rankOf_le_one (r : SylvesterRank R) (a : R) : r.rankOf a ≤ 1 := by
  have h := r.rank_le_cols (Matrix.of fun _ _ => a : RM R 1 1)
  simpa [SylvesterRank.rankOf] using h

end SylvesterRank

end B0177
