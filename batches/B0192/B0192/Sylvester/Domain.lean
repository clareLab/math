module

public import B0192.Sylvester.InnerRank

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {α β γ δ ι κ μ : Type*}

namespace IsSylvesterDomain

variable (hR : IsSylvesterDomain R)
include hR

theorem nullity [Fintype ι] [Fintype μ] [Fintype κ] {A : Matrix ι μ R} {B : Matrix μ κ R}
    (h : A * B = 0) : innerRank A + innerRank B ≤ Fintype.card μ := by
  let eι := Fintype.equivFin ι
  let eμ := Fintype.equivFin μ
  let eκ := Fintype.equivFin κ
  have := hR.2 _ _ _ (A.submatrix eι.symm eμ.symm) (B.submatrix eμ.symm eκ.symm)
    (by rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_zero]; rfl)
  rwa [innerRank_submatrix_equiv, innerRank_submatrix_equiv] at this

theorem add_le_innerRank_fromBlocks [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α γ R) (C : Matrix α δ R) (B : Matrix β δ R) :
    innerRank A + innerRank B ≤ innerRank (fromBlocks A C 0 B) := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank (fromBlocks A C 0 B)
  have hA : A = P.submatrix Sum.inl id * Q.submatrix id Sum.inl := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  have hB : B = P.submatrix Sum.inr id * Q.submatrix id Sum.inr := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  have h0 : P.submatrix Sum.inr id * Q.submatrix id Sum.inl = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using (congrFun (congrFun h (Sum.inr i)) (Sum.inl j)).symm
  have hn := hR.nullity h0
  rw [Fintype.card_fin] at hn
  have h1 : innerRank A ≤ innerRank (Q.submatrix id Sum.inl) := by
    rw [hA]
    exact innerRank_mul_le_right _ _
  have h2 : innerRank B ≤ innerRank (P.submatrix Sum.inr id) := by
    rw [hB]
    exact innerRank_mul_le_left _ _
  omega

theorem add_le_innerRank_fromBlocks' [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α γ R) (C : Matrix β γ R) (B : Matrix β δ R) :
    innerRank A + innerRank B ≤ innerRank (fromBlocks A 0 C B) := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank (fromBlocks A 0 C B)
  have hA : A = P.submatrix Sum.inl id * Q.submatrix id Sum.inl := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  have hB : B = P.submatrix Sum.inr id * Q.submatrix id Sum.inr := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  have h0 : P.submatrix Sum.inl id * Q.submatrix id Sum.inr = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using (congrFun (congrFun h (Sum.inl i)) (Sum.inr j)).symm
  have hn := hR.nullity h0
  rw [Fintype.card_fin] at hn
  have h1 : innerRank A ≤ innerRank (P.submatrix Sum.inl id) := by
    rw [hA]
    exact innerRank_mul_le_left _ _
  have h2 : innerRank B ≤ innerRank (Q.submatrix id Sum.inr) := by
    rw [hB]
    exact innerRank_mul_le_right _ _
  omega

theorem one_le_innerRank_one : 1 ≤ innerRank (1 : Matrix (Fin 1) (Fin 1) R) := by
  have := hR.1
  refine le_innerRank fun s P Q h => ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at this
  · exact hs

theorem innerRank_one_fin : ∀ n : ℕ, innerRank (1 : Matrix (Fin n) (Fin n) R) = n
  | 0 => by
    have := innerRank_le_height (1 : Matrix (Fin 0) (Fin 0) R)
    simpa using this
  | n + 1 => by
    refine le_antisymm ((innerRank_le_height _).trans (by simp)) ?_
    have h := hR.add_le_innerRank_fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0
      (1 : Matrix (Fin 1) (Fin 1) R)
    rw [Matrix.fromBlocks_one, ← Matrix.submatrix_one_equiv finSumFinEquiv,
      innerRank_submatrix_equiv, innerRank_one_fin n] at h
    have h1 := hR.one_le_innerRank_one
    omega

theorem innerRank_one [Fintype ι] [DecidableEq ι] :
    innerRank (1 : Matrix ι ι R) = Fintype.card ι := by
  rw [← Matrix.submatrix_one_equiv (Fintype.equivFin ι), innerRank_submatrix_equiv,
    hR.innerRank_one_fin]

theorem innerRank_fromBlocks_of_zero₂₁ [Fintype α] [Fintype β] [Fintype γ] {B : Matrix α α R}
    (hB : innerRank B = Fintype.card α) (X : Matrix α γ R) (N : Matrix β γ R) :
    innerRank (fromBlocks B X 0 N) = Fintype.card α + innerRank N := by
  refine le_antisymm (innerRank_fromBlocks_le_of_zero₂₁ B X N) ?_
  rw [← hB]
  exact hR.add_le_innerRank_fromBlocks B X N

theorem innerRank_fromBlocks_of_zero₁₂ [Fintype α] [Fintype β] [Fintype γ] {B : Matrix α α R}
    (hB : innerRank B = Fintype.card α) (X : Matrix β α R) (N : Matrix β γ R) :
    innerRank (fromBlocks B 0 X N) = Fintype.card α + innerRank N := by
  refine le_antisymm (innerRank_fromBlocks_le_of_zero₁₂ B X N) ?_
  rw [← hB]
  exact hR.add_le_innerRank_fromBlocks' B X N

theorem innerRank_fromBlocks_diagonal [Fintype α] [Fintype β] {A : Matrix α α R}
    {B : Matrix β β R} (hA : innerRank A = Fintype.card α) (hB : innerRank B = Fintype.card β) :
    innerRank (fromBlocks A 0 0 B) = Fintype.card (α ⊕ β) := by
  rw [hR.innerRank_fromBlocks_of_zero₂₁ hA, hB, Fintype.card_sum]

theorem innerRank_fromBlocks_triangular [Fintype α] [Fintype β] {A : Matrix α α R}
    {B : Matrix β β R} (hA : innerRank A = Fintype.card α) (hB : innerRank B = Fintype.card β)
    (C : Matrix α β R) : innerRank (fromBlocks A C 0 B) = Fintype.card (α ⊕ β) := by
  rw [hR.innerRank_fromBlocks_of_zero₂₁ hA, hB, Fintype.card_sum]

theorem innerRank_fromRows_fromRows_le [Fintype α] [Fintype κ] (X : Matrix α κ R) (Y : Matrix β κ R)
    (Z : Matrix γ κ R) (hY : innerRank (fromRows X Y) = innerRank X)
    (hZ : innerRank (fromRows X Z) = innerRank X) :
    innerRank (fromRows (fromRows X Y) Z) ≤ innerRank X := by
  obtain ⟨s, P, Q, hs, h⟩ := exists_eq_mul_innerRank (fromRows X Y)
  obtain ⟨s', P', Q', hs', h'⟩ := exists_eq_mul_innerRank (fromRows X Z)
  have hX : X = P.submatrix Sum.inl id * Q := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inl i)) j
  have hY' : Y = P.submatrix Sum.inr id * Q := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h (Sum.inr i)) j
  have hX' : X = P'.submatrix Sum.inl id * Q' := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h' (Sum.inl i)) j
  have hZ' : Z = P'.submatrix Sum.inr id * Q' := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h' (Sum.inr i)) j
  have h0 : fromCols (P.submatrix Sum.inl id) (P'.submatrix Sum.inl id) * fromRows Q (-Q') = 0 := by
    rw [fromCols_mul_fromRows, Matrix.mul_neg, ← hX, ← hX', add_neg_cancel]
  have hn := hR.nullity h0
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hn
  have h1 : innerRank X ≤ innerRank (fromCols (P.submatrix Sum.inl id) (P'.submatrix Sum.inl id)) :=
    calc innerRank X ≤ innerRank (P.submatrix Sum.inl id) := by
          rw [hX]
          exact innerRank_mul_le_left _ _
      _ ≤ _ := innerRank_le_fromCols_left _ _
  have h2 : innerRank (fromRows Q (-Q')) ≤ innerRank X := by omega
  have hN : fromRows (fromRows X Y) Z = fromRows (fromRows (fromCols (P.submatrix Sum.inl id) 0)
      (fromCols (P.submatrix Sum.inr id) 0)) (fromCols 0 (-P'.submatrix Sum.inr id)) *
      fromRows Q (-Q') := by
    rw [fromRows_mul, fromRows_mul, fromCols_mul_fromRows, fromCols_mul_fromRows,
      fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, neg_zero]
    rw [← hX, ← hY', ← hZ']
  calc innerRank (fromRows (fromRows X Y) Z) ≤ innerRank (fromRows Q (-Q')) := by
        rw [hN]
        exact innerRank_mul_le_right _ _
    _ ≤ innerRank X := h2

theorem innerRank_fromCols_fromCols_le [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
    (X : Matrix ι α R)
    (Y : Matrix ι β R) (Z : Matrix ι γ R) (hY : innerRank (fromCols X Y) = innerRank X)
    (hZ : innerRank (fromCols X Z) = innerRank X) :
    innerRank (fromCols (fromCols X Y) Z) ≤ innerRank X := by
  obtain ⟨s, P, Q, hs, h⟩ := exists_eq_mul_innerRank (fromCols X Y)
  obtain ⟨s', P', Q', hs', h'⟩ := exists_eq_mul_innerRank (fromCols X Z)
  have hX : X = P * Q.submatrix id Sum.inl := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) (Sum.inl j)
  have hY' : Y = P * Q.submatrix id Sum.inr := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) (Sum.inr j)
  have hX' : X = P' * Q'.submatrix id Sum.inl := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h' i) (Sum.inl j)
  have hZ' : Z = P' * Q'.submatrix id Sum.inr := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h' i) (Sum.inr j)
  have h0 : fromCols P (-P') * fromRows (Q.submatrix id Sum.inl) (Q'.submatrix id Sum.inl) = 0 := by
    rw [fromCols_mul_fromRows, Matrix.neg_mul, ← hX, ← hX', add_neg_cancel]
  have hn := hR.nullity h0
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hn
  have h1 : innerRank X ≤
      innerRank (fromRows (Q.submatrix id Sum.inl) (Q'.submatrix id Sum.inl)) :=
    calc innerRank X ≤ innerRank (Q.submatrix id Sum.inl) := by
          rw [hX]
          exact innerRank_mul_le_right _ _
      _ ≤ _ := innerRank_le_fromRows_left _ _
  have h2 : innerRank (fromCols P (-P')) ≤ innerRank X := by omega
  have hN : fromCols (fromCols X Y) Z = fromCols P (-P') *
      fromCols (fromCols (fromRows (Q.submatrix id Sum.inl) 0)
        (fromRows (Q.submatrix id Sum.inr) 0)) (fromRows 0 (-Q'.submatrix id Sum.inr)) := by
    rw [mul_fromCols, mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromRows,
      fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
    rw [← hX, ← hY', ← hZ']
  calc innerRank (fromCols (fromCols X Y) Z) ≤ innerRank (fromCols P (-P')) := by
        rw [hN]
        exact innerRank_mul_le_left _ _
    _ ≤ innerRank X := h2

theorem innerRank_fromRows_add_le [Fintype α] [Fintype κ] (X : Matrix α κ R)
    (y z : Matrix Unit κ R) {k : ℕ}
    (hy : innerRank (fromRows X y) ≤ k) (hz : innerRank (fromRows X z) ≤ k) :
    innerRank (fromRows X (y + z)) ≤ k := by
  classical
  by_cases hk : innerRank X < k
  · calc innerRank (fromRows X (y + z)) ≤ innerRank X + innerRank (y + z) :=
          innerRank_fromRows_le _ _
      _ ≤ innerRank X + 1 := by
          have := innerRank_le_height (y + z)
          simp only [Fintype.card_unit] at this
          omega
      _ ≤ k := hk
  · have hXy := innerRank_le_fromRows_left X y
    have hXz := innerRank_le_fromRows_left X z
    have hRS := hR.innerRank_fromRows_fromRows_le X y z (by omega) (by omega)
    have hE : fromRows X (y + z) = fromBlocks (fromCols (1 : Matrix α α R) 0) 0
        (fromCols 0 (1 : Matrix Unit Unit R)) (1 : Matrix Unit Unit R) *
        fromRows (fromRows X y) z := by
      rw [fromBlocks_mul_fromRows, fromCols_mul_fromRows, fromCols_mul_fromRows]
      simp
    calc innerRank (fromRows X (y + z)) ≤ innerRank (fromRows (fromRows X y) z) := by
          rw [hE]
          exact innerRank_mul_le_right _ _
      _ ≤ k := by omega

end IsSylvesterDomain

end B0192
