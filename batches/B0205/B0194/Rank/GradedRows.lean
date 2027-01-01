module

public import B0194.Rank.RowRestriction

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ E : Type*} [DivisionRing E]


theorem linearIndependent_of_leading_rows {α : Type*} [Fintype α]
    (M N : Matrix α κ E) (b : α → ℤ) (c : κ → ℤ)
    (ht : ∀ i j, b i < c j → M i j = 0)
    (he : ∀ i j, N i j = if b i = c j then M i j else 0)
    (hn : LinearIndependent E N) : LinearIndependent E M := by
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  by_contra hi
  let S := Finset.univ.filter fun a => f a ≠ 0
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image S b
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let g := fun a => if b a = b k then f a else 0
  have hz : ∑ a, g a • N a = 0 := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : b k = c j
    · have h := congrFun hf j
      rw [Finset.sum_apply] at h
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
      simp only [Pi.smul_apply, smul_eq_mul, g, he, ← hj]
      by_cases ha : f a = 0
      · simp [ha]
      have hle := hm a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      rcases hle.eq_or_lt with h' | h'
      · simp [h']
      · simp [h'.ne, ht a j (h'.trans_eq hj)]
    · refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h : b a = b k <;> simp [g, h, he, hj]
  have h := Fintype.linearIndependent_iff.mp hn g hz k
  exact (Finset.mem_filter.mp hk).2 (by simpa [g] using h)

theorem rowRank_le_of_leading_rows [Fintype κ] [Fintype ι] (M N : Matrix ι κ E)
    (b : ι → ℤ) (c : κ → ℤ) (ht : ∀ i j, b i < c j → M i j = 0)
    (he : ∀ i j, N i j = if b i = c j then M i j else 0) : rowRank N ≤ rowRank M := by
  obtain ⟨α, a, ha, hs, hi⟩ := exists_linearIndependent' E N
  have : Finite α := Finite.of_injective a ha
  let _ := Fintype.ofFinite α
  have hl := linearIndependent_of_leading_rows (M ∘ a) (N ∘ a) (b ∘ a) c
    (fun i => ht (a i)) (fun i => he (a i)) hi
  have hm : span E (Set.range (M ∘ a)) ≤ span E (Set.range M) :=
    span_mono (Set.range_comp_subset_range _ _)
  unfold rowRank
  rw [← hs, finrank_span_eq_card hi, ← finrank_span_eq_card hl]
  exact Submodule.finrank_mono hm

variable {Q : Type*} [Fintype Q] (M N : Matrix (ι × Q) (κ × Q) E) (S : Finset Q)

omit [Fintype Q] in
theorem finrank_rowsOn_eq :
    finrank E (rowsOn M S) = rowRank (Matrix.of fun (p : ι × S) => M (p.1, p.2)) := by
  unfold rowsOn rowRank
  apply congrArg (fun U : Set (κ × Q → E) => finrank E (span E U))
  ext v
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨(i, ⟨x, hx⟩), rfl⟩
  · rintro ⟨⟨i, x⟩, rfl⟩
    exact ⟨i, x.val, x.property, rfl⟩

theorem finrank_rowsOn_le_of_leading_rows [Fintype κ] [Fintype ι] (b c : Q → ℤ)
    (ht : ∀ i j x y, x ∈ S → b x < c y → M (i, x) (j, y) = 0)
    (he : ∀ i j x y, x ∈ S → N (i, x) (j, y) =
      if b x = c y then M (i, x) (j, y) else 0) :
    finrank E (rowsOn N S) ≤ finrank E (rowsOn M S) := by
  rw [finrank_rowsOn_eq, finrank_rowsOn_eq]
  exact rowRank_le_of_leading_rows _ _ (fun p => b p.2) (fun q => c q.2)
    (fun p q => ht _ _ _ _ p.2.property) (fun p q => he _ _ _ _ p.2.property)

end B0194
