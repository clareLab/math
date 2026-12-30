module

public import B0192.Sylvester.SplitRestriction
public import B0192.Sylvester.Incidence

public section

namespace B0192

open Matrix
open LinearMap (range ker)

variable {D : Type*} [DivisionRing D] {I : Type*} [DecidableEq I] [Fintype I]
  {ι κ μ : I → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)]

omit [∀ i, Fintype (ι i)] in
theorem range_blockDiagonal'_projection (W : ∀ i, Matrix (ι i) (κ i) D) (i : I) :
    range (mulVecRight ((blockDiagonal' W).submatrix (Sigma.mk i) id)) =
      range (mulVecRight (W i)) := by
  refine le_antisymm ((range_blockDiagonal'_iff (blockDiagonal' W) W).mp le_rfl i) ?_
  rw [← span_columns_eq_range, ← span_columns_eq_range]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨i, j⟩, ?_⟩
  funext k
  simp only [submatrix_apply, id_eq, blockDiagonal'_apply_eq]

omit [∀ i, Fintype (ι i)] in
theorem range_blockDiagonal'_le_iff (V : ∀ i, Matrix (ι i) (κ i) D)
    (W : ∀ i, Matrix (ι i) (μ i) D) :
    range (mulVecRight (blockDiagonal' V)) ≤ range (mulVecRight (blockDiagonal' W)) ↔
      ∀ i, range (mulVecRight (V i)) ≤ range (mulVecRight (W i)) := by
  rw [range_blockDiagonal'_iff]
  simp only [range_blockDiagonal'_projection]

omit [∀ i, Fintype (ι i)] in
theorem range_blockDiagonal'_fromCols (V : ∀ i, Matrix (ι i) (κ i) D)
    (W : ∀ i, Matrix (ι i) (μ i) D) :
    range (mulVecRight (blockDiagonal' fun i => fromCols (V i) (W i))) =
      range (mulVecRight (blockDiagonal' V)) ⊔ range (mulVecRight (blockDiagonal' W)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [← span_columns_eq_range, ← span_columns_eq_range, ← span_columns_eq_range,
      ← Submodule.span_union]
    apply Submodule.span_mono
    rintro _ ⟨⟨i, j | j⟩, rfl⟩
    · refine Or.inl ⟨⟨i, j⟩, ?_⟩
      funext z
      obtain ⟨k, a⟩ := z
      by_cases h : k = i
      · subst k
        simp only [blockDiagonal'_apply_eq, fromCols_apply_inl]
      dsimp only
      rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]
    · refine Or.inr ⟨⟨i, j⟩, ?_⟩
      funext z
      obtain ⟨k, a⟩ := z
      by_cases h : k = i
      · subst k
        simp only [blockDiagonal'_apply_eq, fromCols_apply_inr]
      dsimp only
      rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]
  · rw [range_blockDiagonal'_le_iff]
    intro i
    rw [range_mulVecRight_fromCols]
    exact le_sup_left
  · rw [range_blockDiagonal'_le_iff]
    intro i
    rw [range_mulVecRight_fromCols]
    exact le_sup_right

theorem columnRank_blockDiagonal'_eq_sum (W : ∀ i, Matrix (ι i) (κ i) D) :
    columnRank (blockDiagonal' W) = ∑ i, columnRank (W i) := by
  choose B X C Y hx hy hc using fun i => exists_factorization (W i)
  have he : range (mulVecRight (blockDiagonal' W)) = range (mulVecRight (blockDiagonal' B)) :=
    le_antisymm ((range_blockDiagonal'_le_iff W B).mpr fun i =>
      (range_mulVecRight_le_iff _ _).mpr ⟨X i, hx i⟩)
      ((range_blockDiagonal'_le_iff B W).mpr fun i =>
        (range_mulVecRight_le_iff _ _).mpr ⟨Y i, hy i⟩)
  rw [columnRank_eq_finrank_range, he, ← columnRank_eq_finrank_range,
    columnRank_blockDiagonal'_of_split B C hc, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem range_map_le_iff_of_divisionRing {E σ τ ν : Type*} [DivisionRing E]
    [Fintype σ] [Fintype τ] [Fintype ν] (f : E →+* D)
    (V : Matrix σ τ E) (W : Matrix σ ν E) :
    range (mulVecRight (V.map f)) ≤ range (mulVecRight (W.map f)) ↔
      range (mulVecRight V) ≤ range (mulVecRight W) := by
  have he : (fromCols W V).map f = fromCols (W.map f) (V.map f) := by
    ext a (b | b) <;> rfl
  rw [← columnRank_fromCols_eq_iff, ← he, columnRank_map, columnRank_map,
    columnRank_fromCols_eq_iff]

end B0192
