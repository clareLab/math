module

public import B0194.Rank.Submodular
public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {R : Type*} [Ring R]

def indicatorMatrix (R : Type*) [Ring R] {α : Type*} (S : Finset α) : Matrix α α R :=
  diagonal fun i => if i ∈ S then 1 else 0

section Masks

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

omit [Fintype β] in
theorem indicatorMatrix_mul_apply (S : Finset α) (M : Matrix α β R) (i : α) (j : β) :
    (indicatorMatrix R S * M : Matrix α β R) i j = if i ∈ S then M i j else 0 := by
  simp [indicatorMatrix, diagonal_mul]

omit [Fintype α] in
theorem mul_indicatorMatrix_apply (T : Finset β) (M : Matrix α β R) (i : α) (j : β) :
    (M * indicatorMatrix R T : Matrix α β R) i j = if j ∈ T then M i j else 0 := by
  simp [indicatorMatrix, mul_diagonal]

variable (s : SylvesterRank R)

theorem rankOf_zero : s.rankOf (0 : Matrix α β R) = 0 := by
  rw [SylvesterRank.rankOf, Matrix.submatrix_zero]
  exact s.rank_zero _ _

theorem le_rankOf_lowerTriangular (W : Matrix α β R) (V : Matrix γ β R) (Z : Matrix γ δ R) :
    s.rankOf W + s.rankOf Z ≤ s.rankOf (fromBlocks W 0 V Z) := by
  have h : (fromBlocks W 0 V Z).submatrix (Equiv.sumComm γ α) (Equiv.sumComm δ β) =
      fromBlocks Z V 0 W :=
    fromBlocks_submatrix_sum_swap_sum_swap W 0 V Z
  rw [← s.rankOf_submatrix_equiv (fromBlocks W 0 V Z) (Equiv.sumComm γ α)
    (Equiv.sumComm δ β), h]
  linarith [s.rankOf_le_fromBlocks Z V W]

theorem rankOf_mul_mul_le {γ' δ' : Type*} [Fintype γ'] [Fintype δ'] (L : Matrix γ' α R)
    (K : Matrix α β R) (N : Matrix β δ' R) : s.rankOf (L * (K * N)) ≤ s.rankOf K :=
  (s.rankOf_mul_le_right _ _).trans (s.rankOf_mul_le_left _ _)

theorem rankOf_mul_mul_le' {γ' δ' : Type*} [Fintype γ'] [Fintype δ'] (L : Matrix γ' α R)
    (K : Matrix α β R) (N : Matrix β δ' R) : s.rankOf (L * K * N) ≤ s.rankOf K :=
  (s.rankOf_mul_le_left _ _).trans (s.rankOf_mul_le_right _ _)

theorem rowMask_submodular [DecidableEq α] (M : Matrix α β R) (X Y : Finset α) :
    s.rankOf (indicatorMatrix R (X ∪ Y) * M) + s.rankOf (indicatorMatrix R (X ∩ Y) * M) ≤
      s.rankOf (indicatorMatrix R X * M) + s.rankOf (indicatorMatrix R Y * M) := by
  have key : fromBlocks (indicatorMatrix R (X ∪ Y) * M) (indicatorMatrix R (Y \ X) * M) 0
      (indicatorMatrix R (X ∩ Y) * M) =
      fromBlocks 1 (indicatorMatrix R (Y \ X)) (-indicatorMatrix R Y : Matrix α α R)
        (1 - indicatorMatrix R (Y \ X) : Matrix α α R) *
        (fromBlocks (indicatorMatrix R X * M) 0 0 (indicatorMatrix R Y * M) *
          fromBlocks 1 0 1 1) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.neg_mul, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.zero_apply, indicatorMatrix_mul_apply] <;>
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy]
  have h1 := s.rankOf_le_fromBlocks (indicatorMatrix R (X ∪ Y) * M)
    (indicatorMatrix R (Y \ X) * M) (indicatorMatrix R (X ∩ Y) * M)
  rw [key] at h1
  have h2 := h1.trans (rankOf_mul_mul_le s _ _ _)
  rw [s.rankOf_fromBlocks_diagonal] at h2
  exact h2

theorem colMask_submodular [DecidableEq β] (M : Matrix α β R) (X Y : Finset β) :
    s.rankOf (M * indicatorMatrix R (X ∪ Y)) + s.rankOf (M * indicatorMatrix R (X ∩ Y)) ≤
      s.rankOf (M * indicatorMatrix R X) + s.rankOf (M * indicatorMatrix R Y) := by
  have key : fromBlocks (M * indicatorMatrix R (X ∪ Y)) 0 (M * indicatorMatrix R (Y \ X))
      (M * indicatorMatrix R (X ∩ Y)) =
      fromBlocks 1 1 0 1 * fromBlocks (M * indicatorMatrix R X) 0 0 (M * indicatorMatrix R Y) *
        fromBlocks 1 (-indicatorMatrix R Y : Matrix β β R) (indicatorMatrix R (Y \ X))
          (1 - indicatorMatrix R (Y \ X) : Matrix β β R) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.mul_neg, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.zero_apply, mul_indicatorMatrix_apply] <;>
      by_cases hx : j ∈ X <;> by_cases hy : j ∈ Y <;> simp [hx, hy]
  have h1 := le_rankOf_lowerTriangular s (M * indicatorMatrix R (X ∪ Y))
    (M * indicatorMatrix R (Y \ X)) (M * indicatorMatrix R (X ∩ Y))
  rw [key] at h1
  have h2 := h1.trans (rankOf_mul_mul_le' s _ _ _)
  rw [s.rankOf_fromBlocks_diagonal] at h2
  exact h2

theorem rankOf_corner_add_le [DecidableEq α] [DecidableEq β]
    (M : Matrix α β R) (S : Finset α) (U : Finset β)
    (hz : ∀ i j, i ∈ S → j ∉ U → M i j = 0) :
    s.rankOf (indicatorMatrix R S * M) + s.rankOf (M * indicatorMatrix R Uᶜ) ≤ s.rankOf M := by
  have h1 : indicatorMatrix R S * M = indicatorMatrix R S * M * indicatorMatrix R U := by
    ext i j
    rw [mul_indicatorMatrix_apply, indicatorMatrix_mul_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ U <;> simp [hi, hj, hz i j]
  have h2 : M * indicatorMatrix R Uᶜ = indicatorMatrix R Sᶜ * M * indicatorMatrix R Uᶜ := by
    ext i j
    rw [mul_indicatorMatrix_apply, mul_indicatorMatrix_apply, indicatorMatrix_mul_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ U <;> simp [hi, hj, hz i j]
  have h4 : indicatorMatrix R S * M * indicatorMatrix R Uᶜ = 0 := by
    ext i j
    rw [mul_indicatorMatrix_apply, indicatorMatrix_mul_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ U <;> simp [hi, hj, hz i j]
  have key : fromRows (indicatorMatrix R S) (indicatorMatrix R Sᶜ) * M *
      fromCols (indicatorMatrix R U) (indicatorMatrix R Uᶜ) =
      fromBlocks (indicatorMatrix R S * M * indicatorMatrix R U) 0
        (indicatorMatrix R Sᶜ * M * indicatorMatrix R U)
        (indicatorMatrix R Sᶜ * M * indicatorMatrix R Uᶜ) := by
    rw [fromRows_mul, fromRows_mul_fromCols, h4]
  have h5 := le_rankOf_lowerTriangular s (indicatorMatrix R S * M * indicatorMatrix R U)
    (indicatorMatrix R Sᶜ * M * indicatorMatrix R U)
    (indicatorMatrix R Sᶜ * M * indicatorMatrix R Uᶜ)
  rw [← key, ← h1, ← h2] at h5
  exact h5.trans ((s.rankOf_mul_le_left _ _).trans (s.rankOf_mul_le_right _ _))

end Masks

section Covering

variable {α β : Type*} [Fintype β]

theorem submodular_cover_real (f : Finset α → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t)
    (A : β → Finset α) (k : ℕ)
    (hc : ∀ x, (Finset.univ.filter fun i => x ∈ A i).card = k) (s : Finset α) :
    k * f s ≤ ∑ i, f (s ∩ A i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert x s hx ih =>
    have h (i : β) : f (s ∩ A i) + (if x ∈ A i then f (insert x s) - f s else 0) ≤
        f (insert x s ∩ A i) := by
      by_cases hi : x ∈ A i
      · rw [ite_eq_left hi]
        have hu : s ∪ (insert x s ∩ A i) = insert x s := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
          by_cases h : y = x
          · simp [h, hi]
          · simp [h]; tauto
        have he : s ∩ (insert x s ∩ A i) = s ∩ A i := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          tauto
        have hh := hs s (insert x s ∩ A i)
        rw [hu, he] at hh
        linarith
      · have he : insert x s ∩ A i = s ∩ A i := by
          ext y
          by_cases h : y = x <;> simp [h, hi]
        simp [hi, he]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul] at hh
    linarith

theorem submodular_translate_real {Q : Type*} [Group Q] [Fintype Q] (f : Finset Q → ℝ)
    (h0 : f ∅ = 0) (hs : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t) (s : Finset Q)
    (r : ℝ) (hr : ∀ g, f (rightShift s g) ≤ r) :
    (s.card : ℝ) * f Finset.univ ≤ Fintype.card Q * r := by
  have h := submodular_cover_real f h0 hs (rightShift s) _ (rightShift_cover s) Finset.univ
  simp only [Finset.univ_inter] at h
  refine h.trans ((Finset.sum_le_sum (fun i _ => hr i)).trans ?_)
  simp

end Covering

section Windows

variable {ι κ Q : Type*} [Fintype ι] [Fintype κ] [Group Q] [Fintype Q] (s : SylvesterRank R)
  (M : Matrix (ι × Q) (κ × Q) R)

def rowWindow (S : Finset Q) : ℝ :=
  s.rankOf (indicatorMatrix R (Finset.univ ×ˢ S) * M)

def columnWindow (T : Finset Q) : ℝ :=
  s.rankOf (M * indicatorMatrix R (Finset.univ ×ˢ T))

omit [Group Q] in
theorem rowWindow_empty : rowWindow s M ∅ = 0 := by
  have h : indicatorMatrix R ((Finset.univ : Finset ι) ×ˢ (∅ : Finset Q)) * M = 0 := by
    ext a b
    simp [indicatorMatrix_mul_apply]
  rw [rowWindow, h, rankOf_zero]

omit [Group Q] in
theorem columnWindow_empty : columnWindow s M ∅ = 0 := by
  have h : M * indicatorMatrix R ((Finset.univ : Finset κ) ×ˢ (∅ : Finset Q)) = 0 := by
    ext a b
    simp [mul_indicatorMatrix_apply]
  rw [columnWindow, h, rankOf_zero]

omit [Group Q] in
theorem rowWindow_univ : rowWindow s M Finset.univ = s.rankOf M := by
  have h : indicatorMatrix R ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset Q)) * M = M := by
    ext a b
    simp [indicatorMatrix_mul_apply]
  rw [rowWindow, h]

omit [Group Q] in
theorem columnWindow_univ : columnWindow s M Finset.univ = s.rankOf M := by
  have h : M * indicatorMatrix R ((Finset.univ : Finset κ) ×ˢ (Finset.univ : Finset Q)) = M := by
    ext a b
    simp [mul_indicatorMatrix_apply]
  rw [columnWindow, h]

omit [Group Q] in
theorem rowWindow_submodular (S T : Finset Q) :
    rowWindow s M (S ∪ T) + rowWindow s M (S ∩ T) ≤ rowWindow s M S + rowWindow s M T := by
  have h := rowMask_submodular s M (Finset.univ ×ˢ S) (Finset.univ ×ˢ T)
  have hu : (Finset.univ : Finset ι) ×ˢ S ∪ Finset.univ ×ˢ T = Finset.univ ×ˢ (S ∪ T) := by
    ext ⟨a, b⟩
    simp
  have hi : (Finset.univ : Finset ι) ×ˢ S ∩ Finset.univ ×ˢ T = Finset.univ ×ˢ (S ∩ T) := by
    ext ⟨a, b⟩
    simp
  rwa [hu, hi] at h

omit [Group Q] in
theorem columnWindow_submodular (S T : Finset Q) :
    columnWindow s M (S ∪ T) + columnWindow s M (S ∩ T) ≤
      columnWindow s M S + columnWindow s M T := by
  have h := colMask_submodular s M (Finset.univ ×ˢ S) (Finset.univ ×ˢ T)
  have hu : (Finset.univ : Finset κ) ×ˢ S ∪ Finset.univ ×ˢ T = Finset.univ ×ˢ (S ∪ T) := by
    ext ⟨a, b⟩
    simp
  have hi : (Finset.univ : Finset κ) ×ˢ S ∩ Finset.univ ×ˢ T = Finset.univ ×ˢ (S ∩ T) := by
    ext ⟨a, b⟩
    simp
  rwa [hu, hi] at h

variable {M}

def shiftEquiv (α : Type*) (g : Q) : α × Q ≃ α × Q :=
  Equiv.prodCongr (Equiv.refl α) (Equiv.mulRight g⁻¹)

theorem rowWindow_shift (he : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (S : Finset Q) (g : Q) : rowWindow s M (rightShift S g) = rowWindow s M S := by
  have h : indicatorMatrix R (Finset.univ ×ˢ rightShift S g) * M =
      (indicatorMatrix R (Finset.univ ×ˢ S) * M).submatrix (shiftEquiv ι g) (shiftEquiv κ g) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    have h1 := he i j (x * g⁻¹) (y * g⁻¹) g
    simp only [inv_mul_cancel_right] at h1
    simp [indicatorMatrix_mul_apply, mem_rightShift, shiftEquiv, h1]
  rw [rowWindow, h, s.rankOf_submatrix_equiv, rowWindow]

theorem columnWindow_shift (he : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (T : Finset Q) (g : Q) : columnWindow s M (rightShift T g) = columnWindow s M T := by
  have h : M * indicatorMatrix R (Finset.univ ×ˢ rightShift T g) =
      (M * indicatorMatrix R (Finset.univ ×ˢ T)).submatrix (shiftEquiv ι g) (shiftEquiv κ g) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    have h1 := he i j (x * g⁻¹) (y * g⁻¹) g
    simp only [inv_mul_cancel_right] at h1
    simp [mul_indicatorMatrix_apply, mem_rightShift, shiftEquiv, h1]
  rw [columnWindow, h, s.rankOf_submatrix_equiv, columnWindow]

theorem window_lower_bound (he : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (S : Finset Q) : (S.card : ℝ) * s.rankOf M ≤ Fintype.card Q * rowWindow s M S := by
  have h := submodular_translate_real (rowWindow s M) (rowWindow_empty s M)
    (rowWindow_submodular s M) S (rowWindow s M S)
    (fun g => (rowWindow_shift s he S g).le)
  rwa [rowWindow_univ] at h

theorem window_upper_bound (he : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (S U : Finset Q) (hz : ∀ i j x y, x ∈ S → y ∉ U → M (i, x) (j, y) = 0) :
    Fintype.card Q * rowWindow s M S ≤ U.card * s.rankOf M := by
  have h1 := rankOf_corner_add_le s M (Finset.univ ×ˢ S) (Finset.univ ×ˢ U)
    (fun a b ha hb => hz a.1 b.1 a.2 b.2 (Finset.mem_product.mp ha).2
      (fun h => hb (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)))
  have hc : ((Finset.univ : Finset κ) ×ˢ U)ᶜ = Finset.univ ×ˢ Uᶜ := by
    ext ⟨j, y⟩
    simp
  rw [hc] at h1
  change rowWindow s M S + columnWindow s M Uᶜ ≤ s.rankOf M at h1
  have h2 := submodular_translate_real (columnWindow s M) (columnWindow_empty s M)
    (columnWindow_submodular s M) Uᶜ (columnWindow s M Uᶜ)
    (fun g => (columnWindow_shift s he Uᶜ g).le)
  rw [columnWindow_univ, Finset.card_compl] at h2
  have h3 : ((Fintype.card Q - U.card : ℕ) : ℝ) = Fintype.card Q - U.card := by
    rw [Nat.cast_sub (Finset.card_le_univ U)]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))
  linarith

end Windows

end B0205
