module

public import B0192.Sylvester.RestrictionRank

@[expose] public section

namespace B0192

open Matrix LinearMap

variable {E D : Type*} [DivisionRing E] [DivisionRing D]
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

omit [Fintype ι] in
theorem range_mulVecRight_fromCols (P : Matrix ι κ D) (Q : Matrix ι μ D) :
    range (mulVecRight (fromCols P Q)) = range (mulVecRight P) ⊔ range (mulVecRight Q) := by
  simp only [← span_columns_eq_range, ← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

omit [Fintype ι] in
theorem columnRank_fromCols_eq_iff (P : Matrix ι κ D) (Q : Matrix ι μ D) :
    columnRank (fromCols P Q) = columnRank P ↔
      range (mulVecRight Q) ≤ range (mulVecRight P) := by
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range, range_mulVecRight_fromCols]
  exact ⟨fun h => sup_eq_left.mp (Submodule.eq_of_le_of_finrank_eq le_sup_left h.symm).symm,
    fun h => by rw [sup_eq_left.mpr h]⟩

omit [Fintype ι] in
theorem range_map_le_of_range_le (f : E →+* D) {V : Matrix ι κ E} {W : Matrix ι μ E}
    (h : range (mulVecRight V) ≤ range (mulVecRight W)) :
    range (mulVecRight (V.map f)) ≤ range (mulVecRight (W.map f)) := by
  obtain ⟨Z, rfl⟩ := (range_mulVecRight_le_iff _ _).mp h
  exact (range_mulVecRight_le_iff _ _).mpr ⟨Z.map f, Matrix.map_mul⟩

omit [Fintype ι] in
theorem exists_fin_matrix_range (W : Matrix ι κ E) :
    ∃ (n : ℕ) (V : Matrix ι (Fin n) E), range (mulVecRight V) = range (mulVecRight W) := by
  classical
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, W.submatrix _root_.id e, ?_⟩
  rw [← span_columns_eq_range, ← span_columns_eq_range]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, rfl⟩

omit [Fintype ι] in
theorem exists_greatest_matrix_range (p : Submodule Eᵐᵒᵖ (κ → E) → Prop)
    (hex : ∃ (n : ℕ) (W : Matrix κ (Fin n) E), p (range (mulVecRight W)))
    (hs : ∀ V W, p V → p W → p (V ⊔ W)) :
    ∃ (n : ℕ) (V : Matrix κ (Fin n) E), p (range (mulVecRight V)) ∧
      ∀ (m : ℕ) (W : Matrix κ (Fin m) E), p (range (mulVecRight W)) →
        range (mulVecRight W) ≤ range (mulVecRight V) := by
  classical
  let q (r : ℕ) := ∃ (n : ℕ) (W : Matrix κ (Fin n) E),
    p (range (mulVecRight W)) ∧ columnRank W = r
  have he : ∃ r, q r := by
    obtain ⟨n, W, h⟩ := hex
    exact ⟨_, n, W, h, rfl⟩
  have hb (r : ℕ) (hr : q r) : r ≤ Fintype.card κ := by
    obtain ⟨n, W, _, rfl⟩ := hr
    rw [columnRank_eq_innerRank]
    exact innerRank_le_height W
  obtain ⟨r, hr⟩ := he
  obtain ⟨n, V, hv, hvr⟩ := Nat.findGreatest_spec (P := q) (hb r hr) hr
  refine ⟨n, V, hv, fun m W hw => ?_⟩
  obtain ⟨l, T, ht⟩ := exists_fin_matrix_range (fromCols V W)
  rw [range_mulVecRight_fromCols] at ht
  have hpt : p (range (mulVecRight T)) := by rw [ht]; exact hs _ _ hv hw
  have hle : columnRank T ≤ columnRank V := by
    rw [hvr]
    have hq : q (columnRank T) := ⟨l, T, hpt, rfl⟩
    exact Nat.le_findGreatest (hb _ hq) hq
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range, ht] at hle
  exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_eq le_sup_left
    (le_antisymm (Submodule.finrank_mono le_sup_left) hle)).symm

end B0192
