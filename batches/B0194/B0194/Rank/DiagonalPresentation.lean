module

public import B0194.Rank.DiagonalRank
public import B0194.Rank.ProjectedRank

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

universe u

variable {R : Type*} [Ring R] {I : Type u} [Fintype I] {J K E : I → Type u}
  [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Fintype (E i)]

def projection (R : Type*) [Ring R] (J : I → Type u) (a : I) :
    Matrix (J a) (Σ i, J i) R :=
  (1 : Matrix (Σ i, J i) (Σ i, J i) R).submatrix (Sigma.mk a) id

def inclusion (R : Type*) [Ring R] (J : I → Type u) (a : I) :
    Matrix (Σ i, J i) (J a) R :=
  (1 : Matrix (Σ i, J i) (Σ i, J i) R).submatrix id (Sigma.mk a)

theorem projection_mul {κ : Type*} (a : I) (M : Matrix (Σ i, J i) κ R) :
    projection R J a * M = M.submatrix (Sigma.mk a) id := by
  unfold projection
  conv_lhs => rhs; rw [← M.submatrix_id_id]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]

theorem mul_inclusion {κ : Type*} (a : I) (M : Matrix κ (Σ i, J i) R) :
    M * inclusion R J a = M.submatrix id (Sigma.mk a) := by
  unfold inclusion
  conv_lhs => lhs; rw [← M.submatrix_id_id]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]

theorem projection_diagonal (a : I) (A : ∀ i, Matrix (J i) (K i) R) :
    projection R J a * blockDiagonal' A = A a * projection R K a := by
  rw [projection_mul]
  ext i ⟨b, j⟩
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  by_cases h : a = b
  · subst b
    have he (k : K a) : (Sigma.mk a k : Σ i, K i) = ⟨a, j⟩ ↔ k = j :=
      ⟨fun h => sigma_mk_injective h, congrArg _⟩
    simp [projection, Matrix.one_apply, he]
  · have he (k : K a) : (Sigma.mk a k : Σ i, K i) ≠ ⟨b, j⟩ :=
      fun hk => h (congrArg Sigma.fst hk)
    simp [projection, blockDiagonal'_apply_ne _ _ _ h, he]

theorem diagonal_inclusion (a : I) (A : ∀ i, Matrix (J i) (K i) R) :
    blockDiagonal' A * inclusion R K a = inclusion R J a * A a := by
  rw [mul_inclusion]
  ext ⟨b, j⟩ i
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  by_cases h : b = a
  · subst b
    have he (k : J a) : (Sigma.mk a j : Σ i, J i) = ⟨a, k⟩ ↔ j = k :=
      ⟨fun h => sigma_mk_injective h, congrArg _⟩
    simp [inclusion, Matrix.one_apply, he]
  · have he (k : J a) : (Sigma.mk b j : Σ i, J i) ≠ ⟨a, k⟩ :=
      fun hk => h (congrArg Sigma.fst hk)
    simp [inclusion, blockDiagonal'_apply_ne _ _ _ h, he]

theorem ppLength_diagonal (p : SylvesterRank R) (A : ∀ i, Matrix (E i) (J i) R)
    (B : ∀ i, Matrix (E i) (K i) R) :
    p.ppLength (blockDiagonal' A) (blockDiagonal' B) = ∑ i, p.ppLength (A i) (B i) := by
  let Z := fun i => fromCols (A i) (B i)
  have he : blockDiagonal' Z = (fromCols (blockDiagonal' A) (blockDiagonal' B)).submatrix
      (Equiv.refl _) (Equiv.sigmaSumDistrib J K) := by
    ext ⟨i, x⟩ ⟨j, y | y⟩
    · change _ = blockDiagonal' A ⟨i, x⟩ ⟨j, y⟩
      by_cases h : i = j
      · subst j
        rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
        rfl
      rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]
    · change _ = blockDiagonal' B ⟨i, x⟩ ⟨j, y⟩
      by_cases h : i = j
      · subst j
        rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
        rfl
      rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]
  have hz := congrArg p.rankOf he
  rw [rankOf_submatrix_equiv, rankOf_blockDiagonal'] at hz
  simp only [ppLength, ← hz, rankOf_blockDiagonal', Fintype.card_sigma, Nat.cast_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Z]

end B0194.SylvesterRank
