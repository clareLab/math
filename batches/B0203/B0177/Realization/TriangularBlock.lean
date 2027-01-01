module

public import B0177.Realization.FieldMatrix
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u v

namespace SylvesterRank

variable {A : Type u} [Ring A] (r : SylvesterRank A)

theorem rankOn_add_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (N₁ N₂ : Matrix ι κ A) (P : Matrix ι ι A) (Q : Matrix κ κ A)
    (h₁ : P * N₁ = N₁) (h₂ : P * N₂ = 0) (h₃ : N₁ * Q = N₁) (h₄ : N₂ * Q = 0) :
    r.rankOn (N₁ + N₂) = r.rankOn N₁ + r.rankOn N₂ := by
  rw [← r.rankOn_fromBlocks_zero]
  have e₁ : fromRows P (1 - P) * (N₁ + N₂) * fromCols Q (1 - Q) = fromBlocks N₁ 0 0 N₂ := by
    rw [fromRows_mul, fromRows_mul_fromCols]
    have a₁ : P * (N₁ + N₂) = N₁ := by rw [Matrix.mul_add, h₁, h₂, add_zero]
    have a₂ : (1 - P) * (N₁ + N₂) = N₂ := by
      rw [Matrix.sub_mul, Matrix.one_mul, a₁]
      abel
    rw [a₁, a₂, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, h₃, h₄,
      sub_self, sub_zero]
  have e₂ : N₁ + N₂ = fromCols (1 : Matrix ι ι A) 1 * fromBlocks N₁ 0 0 N₂ *
      fromRows (1 : Matrix κ κ A) 1 := by
    rw [← fromRows_fromCols_eq_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul,
      Matrix.add_mul, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [e₂]
    exact (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)
  · rw [← e₁]
    exact (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)

theorem rankOn_fromBlocks_zero_corner {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] (C : Matrix ι κ' A) :
    r.rankOn (fromBlocks (0 : Matrix ι κ A) C (0 : Matrix ι' κ A) (0 : Matrix ι' κ' A)) =
      r.rankOn C := by
  have h : (fromBlocks (0 : Matrix ι κ A) C (0 : Matrix ι' κ A) (0 : Matrix ι' κ' A)).submatrix
      (Equiv.refl _) (Equiv.sumComm κ' κ) = fromBlocks C 0 0 0 := by
    ext (i | i) (j | j) <;> rfl
  rw [← r.rankOn_submatrix_equiv _ (Equiv.refl _) (Equiv.sumComm κ' κ), h,
    r.rankOn_fromBlocks_zero, r.rankOn_zero, add_zero]

variable {K : Type v} [Field K] [Algebra K A]

theorem diagonal_mul_map_algebraMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (x : A) (M : Matrix α β K) :
    Matrix.diagonal (fun _ : α => x) * M.map (algebraMap K A) =
      M.map (algebraMap K A) * Matrix.diagonal (fun _ : β => x) := by
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Algebra.commutes]

end SylvesterRank

section Triangular

variable {K : Type v} [Field K] {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

theorem exists_inner_inverse (D : Matrix ι κ K) : ∃ G : Matrix κ ι K, D * G * D = D := by
  obtain ⟨B, C, B', C', hD, hB, hC⟩ := exists_rank_factorization D
  refine ⟨C' * B', ?_⟩
  have h : B * C * (C' * B') * (B * C) = B * C := by
    rw [Matrix.mul_assoc B C, ← Matrix.mul_assoc C C', hC, Matrix.one_mul,
      Matrix.mul_assoc B B', ← Matrix.mul_assoc B', hB, Matrix.one_mul]
  rwa [← hD] at h

theorem exists_rank_upperTriangular_formula (D₁ : Matrix ι κ K) (E : Matrix ι κ' K)
    (D₂ : Matrix ι' κ' K) :
    ∃ g : ℕ, ∀ (A : Type u) [Ring A] [Algebra K A] (r : SylvesterRank A) (x : A),
      r.rankOn (fromBlocks (D₁.map (algebraMap K A))
        (E.map (algebraMap K A) * Matrix.diagonal (fun _ => x)) 0 (D₂.map (algebraMap K A))) =
        D₁.rank + D₂.rank + g * r.rankOf x := by
  obtain ⟨G₁, hG₁⟩ := exists_inner_inverse D₁
  obtain ⟨G₂, hG₂⟩ := exists_inner_inverse D₂
  refine ⟨((1 - D₁ * G₁) * E * (1 - G₂ * D₂)).rank, fun A _ _ r x => ?_⟩
  set φ : K →+* A := algebraMap K A
  set X : Matrix κ' κ' A := Matrix.diagonal fun _ => x
  set P₁ : Matrix ι ι A := (D₁ * G₁).map φ with hP₁
  set P₂ : Matrix κ' κ' A := (G₂ * D₂).map φ with hP₂
  have hDG : D₁.map φ * G₁.map φ = P₁ := (Matrix.map_mul).symm
  have hGD : G₂.map φ * D₂.map φ = P₂ := (Matrix.map_mul).symm
  have hP : P₁ * D₁.map φ = D₁.map φ := by rw [hP₁, ← Matrix.map_mul, hG₁]
  have hQ : D₂.map φ * P₂ = D₂.map φ := by rw [hP₂, ← Matrix.map_mul, ← Matrix.mul_assoc, hG₂]
  have hPP : P₁ * P₁ = P₁ := by rw [hP₁, ← Matrix.map_mul, ← Matrix.mul_assoc, hG₁]
  have hQQ : P₂ * P₂ = P₂ := by
    rw [hP₂, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D₂, hG₂]
  have hX : X * P₂ = P₂ * X := SylvesterRank.diagonal_mul_map_algebraMap x _
  set Y : Matrix ι κ' A := (1 - P₁) * E.map φ with hY
  have hH : ((1 - D₁ * G₁) * E * (1 - G₂ * D₂)).map φ = Y * (1 - P₂) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub φ),
      Matrix.map_sub _ (map_sub φ), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hNU : fromBlocks (D₁.map φ) (E.map φ * X) 0 (D₂.map φ) *
      fromBlocks 1 (-(G₁.map φ * E.map φ * X)) 0 1 =
        fromBlocks (D₁.map φ) (Y * X) 0 (D₂.map φ) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDG, hY,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
      abel
    · simp
    · simp
  have hLY : fromBlocks 1 (-(Y * X * G₂.map φ)) 0 1 * fromBlocks (D₁.map φ) (Y * X) 0 (D₂.map φ) =
      fromBlocks (D₁.map φ) (Y * (1 - P₂) * X) 0 (D₂.map φ) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc (Y * X), hGD, Matrix.mul_assoc Y X, hX,
        ← Matrix.mul_assoc Y, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    · simp
    · simp
  have hL : fromBlocks 1 (Y * X * G₂.map φ) 0 1 * fromBlocks 1 (-(Y * X * G₂.map φ)) 0 1 =
      (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') A) := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp
  have hU : fromBlocks 1 (-(G₁.map φ * E.map φ * X)) 0 1 *
      fromBlocks 1 (G₁.map φ * E.map φ * X) 0 1 =
      (1 : Matrix (κ ⊕ κ') (κ ⊕ κ') A) := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp
  have h₁ := r.rankOn_mul_mul_of_inverses (fromBlocks 1 (-(Y * X * G₂.map φ)) 0 1)
    (fromBlocks (D₁.map φ) (E.map φ * X) 0 (D₂.map φ))
    (fromBlocks 1 (-(G₁.map φ * E.map φ * X)) 0 1)
    _ _ hL hU
  rw [Matrix.mul_assoc, hNU, hLY] at h₁
  have hsplit : fromBlocks (D₁.map φ) (Y * (1 - P₂) * X) 0 (D₂.map φ) =
      fromBlocks (D₁.map φ) 0 0 (D₂.map φ) + fromBlocks 0 (Y * (1 - P₂) * X) 0 0 := by
    rw [fromBlocks_add]
    simp
  have hPY : P₁ * Y = 0 := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, Matrix.zero_mul]
  have hYQ : Y * (1 - P₂) * X * P₂ = 0 := by
    rw [Matrix.mul_assoc _ X, hX, ← Matrix.mul_assoc, Matrix.mul_assoc Y, Matrix.sub_mul,
      Matrix.one_mul, hQQ, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [← h₁, hsplit, r.rankOn_add_of_orthogonal _ _ (fromBlocks P₁ 0 0 1) (fromBlocks 1 0 0 P₂)]
  · rw [r.rankOn_fromBlocks_zero, r.rankOn_fromBlocks_zero_corner, r.rankOn_map_algebraMap,
      r.rankOn_map_algebraMap, ← hH, r.rankOn_map_algebraMap_mul_diagonal]
  · rw [fromBlocks_multiply, hP]
    simp
  · rw [fromBlocks_multiply]
    have h0 : P₁ * (Y * (1 - P₂) * X) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPY, Matrix.zero_mul, Matrix.zero_mul]
    simp [h0]
  · rw [fromBlocks_multiply, hQ]
    simp
  · rw [fromBlocks_multiply]
    simp [hYQ]

end Triangular

end B0177
