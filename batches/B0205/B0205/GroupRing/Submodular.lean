module

public import B0194.Rank.Reindex
public import B0194.Rank.Submodular
public import B0194.Rank.RankLimit
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section

namespace B0205.GroupRing

open Matrix B0194
open scoped Classical

variable {R : Type*} [Ring R]

def indicatorDiagonal (R : Type*) [Ring R] {α : Type*} (X : Finset α) : Matrix α α R :=
  diagonal fun a => if a ∈ X then 1 else 0

section Basic

variable {α κ ι ν μ : Type*} [Fintype α] [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]

omit [Fintype κ] in
theorem indicatorDiagonal_mul_apply (X : Finset α) (M : Matrix α κ R) (a : α) (k : κ) :
    (indicatorDiagonal R X * M) a k = if a ∈ X then M a k else 0 := by
  simp [indicatorDiagonal, diagonal_mul]

omit [Fintype α] in
theorem mul_indicatorDiagonal_apply (Y : Finset κ) (M : Matrix α κ R) (a : α) (k : κ) :
    (M * indicatorDiagonal R Y) a k = if k ∈ Y then M a k else 0 := by
  simp [indicatorDiagonal, mul_diagonal]

variable (s : SylvesterRank R)

theorem rankOf_zero : s.rankOf (0 : Matrix α κ R) = 0 := by
  rw [SylvesterRank.rankOf, submatrix_zero]
  exact s.rank_zero _ _

theorem rankOf_nonneg (M : Matrix α κ R) : 0 ≤ s.rankOf M :=
  s.rank_nonneg _

theorem rankOf_le_card (M : Matrix α κ R) : s.rankOf M ≤ Fintype.card κ :=
  s.rank_le_width _

theorem rankOf_le_fromBlocks_lower (A : Matrix ι κ R) (C : Matrix ν κ R) (B : Matrix ν μ R) :
    s.rankOf A + s.rankOf B ≤ s.rankOf (fromBlocks A 0 C B) := by
  have he : (fromBlocks A 0 C B).submatrix (Equiv.sumComm ν ι) (Equiv.sumComm μ κ) =
      fromBlocks B C 0 A :=
    fromBlocks_submatrix_sum_swap_sum_swap A 0 C B
  have h := s.rankOf_le_fromBlocks B C A
  rw [← he, s.rankOf_submatrix_equiv] at h
  linarith

theorem rankOf_rows_union_add_inter (M : Matrix α κ R) (X Y : Finset α) :
    s.rankOf (indicatorDiagonal R (X ∪ Y) * M) + s.rankOf (indicatorDiagonal R (X ∩ Y) * M) ≤
      s.rankOf (indicatorDiagonal R X * M) + s.rankOf (indicatorDiagonal R Y * M) := by
  let a : α → R := fun u => if u ∈ X then 1 else 0
  let b : α → R := fun u => if u ∈ X then 0 else if u ∈ Y then 1 else 0
  let c : α → R := fun u => if u ∈ X ∧ u ∈ Y then -1 else 0
  let d : α → R := fun u => if u ∈ X ∧ u ∈ Y then 1 else 0
  let N := fromBlocks (indicatorDiagonal R X * M) 0 0 (indicatorDiagonal R Y * M)
  let L : Matrix (α ⊕ α) (α ⊕ α) R :=
    fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)
  let T : Matrix (κ ⊕ κ) (κ ⊕ κ) R := fromBlocks 1 0 1 1
  have he : L * N * T = fromBlocks (indicatorDiagonal R (X ∪ Y) * M)
      (diagonal b * (indicatorDiagonal R Y * M)) 0 (indicatorDiagonal R (X ∩ Y) * M) := by
    simp only [L, N, T, fromBlocks_multiply, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_one]
    refine fromBlocks_inj.mpr ⟨?_, rfl, ?_, ?_⟩
    · ext u k
      simp only [Matrix.add_apply, diagonal_mul, indicatorDiagonal_mul_apply, a, b,
        Finset.mem_union]
      split_ifs <;> simp_all
    · ext u k
      simp only [Matrix.add_apply, diagonal_mul, indicatorDiagonal_mul_apply, c, d,
        Matrix.zero_apply]
      split_ifs <;> simp_all
    · ext u k
      simp only [diagonal_mul, indicatorDiagonal_mul_apply, d, Finset.mem_inter]
      split_ifs <;> simp_all
  have h1 := s.rankOf_le_fromBlocks (indicatorDiagonal R (X ∪ Y) * M)
    (diagonal b * (indicatorDiagonal R Y * M)) (indicatorDiagonal R (X ∩ Y) * M)
  have h2 : s.rankOf (L * N * T) ≤ s.rankOf N :=
    (s.rankOf_mul_le_left (L * N) T).trans (s.rankOf_mul_le_right L N)
  have h3 : s.rankOf N =
      s.rankOf (indicatorDiagonal R X * M) + s.rankOf (indicatorDiagonal R Y * M) :=
    s.rankOf_fromBlocks_diagonal _ _
  rw [he] at h2
  linarith

theorem rankOf_cols_union_add_inter (M : Matrix α κ R) (X Y : Finset κ) :
    s.rankOf (M * indicatorDiagonal R (X ∪ Y)) + s.rankOf (M * indicatorDiagonal R (X ∩ Y)) ≤
      s.rankOf (M * indicatorDiagonal R X) + s.rankOf (M * indicatorDiagonal R Y) := by
  let a : κ → R := fun u => if u ∈ X then 1 else 0
  let b : κ → R := fun u => if u ∈ X then 0 else if u ∈ Y then 1 else 0
  let c : κ → R := fun u => if u ∈ X ∧ u ∈ Y then -1 else 0
  let d : κ → R := fun u => if u ∈ X ∧ u ∈ Y then 1 else 0
  let N := fromBlocks (M * indicatorDiagonal R X) 0 0 (M * indicatorDiagonal R Y)
  let L : Matrix (α ⊕ α) (α ⊕ α) R := fromBlocks 1 1 0 1
  let T : Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
    fromBlocks (diagonal a) (diagonal c) (diagonal b) (diagonal d)
  have he : L * N * T = fromBlocks (M * indicatorDiagonal R (X ∪ Y)) 0
      (M * indicatorDiagonal R Y * diagonal b) (M * indicatorDiagonal R (X ∩ Y)) := by
    simp only [L, N, T, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.one_mul]
    refine fromBlocks_inj.mpr ⟨?_, ?_, rfl, ?_⟩
    · ext u k
      simp only [Matrix.add_apply, mul_diagonal, mul_indicatorDiagonal_apply, a, b,
        Finset.mem_union]
      split_ifs <;> simp_all
    · ext u k
      simp only [Matrix.add_apply, mul_diagonal, mul_indicatorDiagonal_apply, c, d,
        Matrix.zero_apply]
      split_ifs <;> simp_all
    · ext u k
      simp only [mul_diagonal, mul_indicatorDiagonal_apply, d, Finset.mem_inter]
      split_ifs <;> simp_all
  have h1 := rankOf_le_fromBlocks_lower s (M * indicatorDiagonal R (X ∪ Y))
    (M * indicatorDiagonal R Y * diagonal b) (M * indicatorDiagonal R (X ∩ Y))
  have h2 : s.rankOf (L * N * T) ≤ s.rankOf N :=
    (s.rankOf_mul_le_left (L * N) T).trans (s.rankOf_mul_le_right L N)
  have h3 : s.rankOf N =
      s.rankOf (M * indicatorDiagonal R X) + s.rankOf (M * indicatorDiagonal R Y) :=
    s.rankOf_fromBlocks_diagonal _ _
  rw [he] at h2
  linarith

omit [Fintype α] in
theorem indicatorDiagonal_congr {A B : Finset α} (h : ∀ a, a ∈ A ↔ a ∈ B) :
    indicatorDiagonal R A = indicatorDiagonal R B := by
  ext a b
  simp [indicatorDiagonal, diagonal_apply, h]

theorem rankOf_rows_submodular (M : Matrix α κ R) (X Y Z W : Finset α)
    (hZ : ∀ a, a ∈ Z ↔ a ∈ X ∨ a ∈ Y) (hW : ∀ a, a ∈ W ↔ a ∈ X ∧ a ∈ Y) :
    s.rankOf (indicatorDiagonal R Z * M) + s.rankOf (indicatorDiagonal R W * M) ≤
      s.rankOf (indicatorDiagonal R X * M) + s.rankOf (indicatorDiagonal R Y * M) := by
  rw [indicatorDiagonal_congr (A := Z) (B := X ∪ Y) (by simpa using hZ),
    indicatorDiagonal_congr (A := W) (B := X ∩ Y) (by simpa using hW)]
  exact rankOf_rows_union_add_inter s M X Y

theorem rankOf_cols_submodular (M : Matrix α κ R) (X Y Z W : Finset κ)
    (hZ : ∀ a, a ∈ Z ↔ a ∈ X ∨ a ∈ Y) (hW : ∀ a, a ∈ W ↔ a ∈ X ∧ a ∈ Y) :
    s.rankOf (M * indicatorDiagonal R Z) + s.rankOf (M * indicatorDiagonal R W) ≤
      s.rankOf (M * indicatorDiagonal R X) + s.rankOf (M * indicatorDiagonal R Y) := by
  rw [indicatorDiagonal_congr (A := Z) (B := X ∪ Y) (by simpa using hZ),
    indicatorDiagonal_congr (A := W) (B := X ∩ Y) (by simpa using hW)]
  exact rankOf_cols_union_add_inter s M X Y

end Basic

theorem submodular_cover_real {α β : Type*} [Fintype β] (f : Finset α → ℝ) (h0 : f ∅ = 0)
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

section Window

variable {ι κ Q : Type*} [Fintype ι] [Fintype κ] [Group Q] [Fintype Q]
  (s : SylvesterRank R) (M : Matrix (ι × Q) (κ × Q) R)

variable {M}

omit [Fintype κ] in
theorem rows_rightShift (hM : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (X : Finset Q) (g : Q) :
    indicatorDiagonal R (Finset.univ ×ˢ rightShift X g) * M =
      (indicatorDiagonal R (Finset.univ ×ˢ X) * M).submatrix
        (Equiv.prodCongr (Equiv.refl ι) (Equiv.mulRight g⁻¹))
        (Equiv.prodCongr (Equiv.refl κ) (Equiv.mulRight g⁻¹)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [indicatorDiagonal_mul_apply, mem_rightShift, hM]

omit [Fintype ι] in
theorem cols_rightShift (hM : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (Y : Finset Q) (g : Q) :
    M * indicatorDiagonal R (Finset.univ ×ˢ rightShift Y g) =
      (M * indicatorDiagonal R (Finset.univ ×ˢ Y)).submatrix
        (Equiv.prodCongr (Equiv.refl ι) (Equiv.mulRight g⁻¹))
        (Equiv.prodCongr (Equiv.refl κ) (Equiv.mulRight g⁻¹)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [mul_indicatorDiagonal_apply, mem_rightShift, hM]

variable (M) in
def rowRestrictedRank (X : Finset Q) : ℝ :=
  s.rankOf (indicatorDiagonal R ((Finset.univ : Finset ι) ×ˢ X) * M)

variable (M) in
def columnRestrictedRank (Y : Finset Q) : ℝ :=
  s.rankOf (M * indicatorDiagonal R ((Finset.univ : Finset κ) ×ˢ Y))

omit [Group Q] in
variable (M) in
theorem rowRestrictedRank_empty : rowRestrictedRank s M ∅ = 0 := by
  have he : indicatorDiagonal R ((Finset.univ : Finset ι) ×ˢ (∅ : Finset Q)) * M = 0 := by
    ext p q
    simp [indicatorDiagonal_mul_apply]
  rw [rowRestrictedRank, he, rankOf_zero]

omit [Group Q] in
variable (M) in
theorem columnRestrictedRank_empty : columnRestrictedRank s M ∅ = 0 := by
  have he : M * indicatorDiagonal R ((Finset.univ : Finset κ) ×ˢ (∅ : Finset Q)) = 0 := by
    ext p q
    simp [mul_indicatorDiagonal_apply]
  rw [columnRestrictedRank, he, rankOf_zero]

omit [Group Q] in
variable (M) in
theorem rowRestrictedRank_univ : rowRestrictedRank s M Finset.univ = s.rankOf M := by
  have he : indicatorDiagonal R ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset Q)) * M =
      M := by
    ext p q
    simp [indicatorDiagonal_mul_apply]
  rw [rowRestrictedRank, he]

omit [Group Q] in
variable (M) in
theorem columnRestrictedRank_univ : columnRestrictedRank s M Finset.univ = s.rankOf M := by
  have he : M * indicatorDiagonal R ((Finset.univ : Finset κ) ×ˢ (Finset.univ : Finset Q)) =
      M := by
    ext p q
    simp [mul_indicatorDiagonal_apply]
  rw [columnRestrictedRank, he]

omit [Group Q] in
variable (M) in
theorem rowRestrictedRank_union_add_inter (X Y : Finset Q) :
    rowRestrictedRank s M (X ∪ Y) + rowRestrictedRank s M (X ∩ Y) ≤
      rowRestrictedRank s M X + rowRestrictedRank s M Y := by
  exact rankOf_rows_submodular s M _ _ _ _ (fun p => by simp) (fun p => by simp)

omit [Group Q] in
variable (M) in
theorem columnRestrictedRank_union_add_inter (X Y : Finset Q) :
    columnRestrictedRank s M (X ∪ Y) + columnRestrictedRank s M (X ∩ Y) ≤
      columnRestrictedRank s M X + columnRestrictedRank s M Y := by
  exact rankOf_cols_submodular s M _ _ _ _ (fun p => by simp) (fun p => by simp)

theorem rowRestrictedRank_rightShift
    (hM : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y)) (X : Finset Q) (g : Q) :
    rowRestrictedRank s M (rightShift X g) = rowRestrictedRank s M X := by
  rw [rowRestrictedRank, rowRestrictedRank, rows_rightShift hM, s.rankOf_submatrix_equiv]

theorem columnRestrictedRank_rightShift
    (hM : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y)) (Y : Finset Q) (g : Q) :
    columnRestrictedRank s M (rightShift Y g) = columnRestrictedRank s M Y := by
  rw [columnRestrictedRank, columnRestrictedRank, cols_rightShift hM, s.rankOf_submatrix_equiv]

omit [Group Q] in
theorem rowRestrictedRank_add_columnRestrictedRank (S U : Finset Q)
    (hz : ∀ i j x y, x ∈ S → y ∉ U → M (i, x) (j, y) = 0) :
    rowRestrictedRank s M S + columnRestrictedRank s M Uᶜ ≤ s.rankOf M := by
  let L : Matrix ((ι × Q) ⊕ (ι × Q)) (ι × Q) R :=
    fromRows (indicatorDiagonal R (Finset.univ ×ˢ Sᶜ)) (indicatorDiagonal R (Finset.univ ×ˢ S))
  let T : Matrix (κ × Q) ((κ × Q) ⊕ (κ × Q)) R :=
    fromCols (indicatorDiagonal R (Finset.univ ×ˢ Uᶜ)) (indicatorDiagonal R (Finset.univ ×ˢ U))
  have he : L * M * T = fromBlocks (M * indicatorDiagonal R (Finset.univ ×ˢ Uᶜ))
      (indicatorDiagonal R (Finset.univ ×ˢ Sᶜ) * M * indicatorDiagonal R (Finset.univ ×ˢ U)) 0
      (indicatorDiagonal R (Finset.univ ×ˢ S) * M) := by
    simp only [L, T]
    rw [fromRows_mul, fromRows_mul_fromCols]
    refine fromBlocks_inj.mpr ⟨?_, rfl, ?_, ?_⟩
    · ext ⟨i, x⟩ ⟨j, y⟩
      simp only [mul_indicatorDiagonal_apply, indicatorDiagonal_mul_apply, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_compl]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ U <;> simp [hx, hy, hz i j x y]
    · ext ⟨i, x⟩ ⟨j, y⟩
      simp only [mul_indicatorDiagonal_apply, indicatorDiagonal_mul_apply, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_compl, Matrix.zero_apply]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ U <;> simp [hx, hy, hz i j x y]
    · ext ⟨i, x⟩ ⟨j, y⟩
      simp only [mul_indicatorDiagonal_apply, indicatorDiagonal_mul_apply, Finset.mem_product,
        Finset.mem_univ, true_and]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ U <;> simp [hx, hy, hz i j x y]
  have h1 := s.rankOf_le_fromBlocks (M * indicatorDiagonal R ((Finset.univ : Finset κ) ×ˢ Uᶜ))
    (indicatorDiagonal R ((Finset.univ : Finset ι) ×ˢ Sᶜ) * M *
      indicatorDiagonal R ((Finset.univ : Finset κ) ×ˢ U))
    (indicatorDiagonal R ((Finset.univ : Finset ι) ×ˢ S) * M)
  have h2 : s.rankOf (L * M * T) ≤ s.rankOf M :=
    (s.rankOf_mul_le_left (L * M) T).trans (s.rankOf_mul_le_right L M)
  rw [he] at h2
  unfold rowRestrictedRank columnRestrictedRank
  linarith

theorem window_bounds (hM : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))
    (S U : Finset Q) (hz : ∀ i j x y, x ∈ S → y ∉ U → M (i, x) (j, y) = 0) :
    (S.card : ℝ) * s.rankOf M ≤ Fintype.card Q * rowRestrictedRank s M S ∧
      (Fintype.card Q : ℝ) * rowRestrictedRank s M S ≤ U.card * s.rankOf M := by
  refine ⟨?_, ?_⟩
  · have hc := submodular_cover_real (rowRestrictedRank s M) (rowRestrictedRank_empty s M)
      (rowRestrictedRank_union_add_inter s M) (rightShift S) S.card (rightShift_cover S)
      Finset.univ
    simp only [Finset.univ_inter, rowRestrictedRank_rightShift s hM, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hc
    rw [rowRestrictedRank_univ] at hc
    exact hc
  · have hb := rowRestrictedRank_add_columnRestrictedRank s S U hz
    have hc := submodular_cover_real (columnRestrictedRank s M) (columnRestrictedRank_empty s M)
      (columnRestrictedRank_union_add_inter s M) (rightShift Uᶜ) Uᶜ.card (rightShift_cover Uᶜ)
      Finset.univ
    simp only [Finset.univ_inter, columnRestrictedRank_rightShift s hM, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hc
    rw [columnRestrictedRank_univ, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ U)] at hc
    have hq : (0 : ℝ) ≤ Fintype.card Q := by positivity
    have k1 := mul_le_mul_of_nonneg_left hb hq
    linarith

end Window

end B0205.GroupRing
