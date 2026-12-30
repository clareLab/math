module

public import B0192.Criteria.Incidence.ColumnSpace

@[expose] public section

namespace B0192

open Matrix
open LinearMap (range ker)

variable {D : Type*} [DivisionRing D] {I : Type*} [DecidableEq I] [Fintype I]
  {ι : I → Type*} [∀ i, Fintype (ι i)] {μ : Type*} [Fintype μ]
  {E : I → Type*} [∀ i, DivisionRing (E i)] {n m : I → ℕ}

noncomputable def incidenceBlock (f : ∀ i, E i →+* D)
    (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)) :=
  blockDiagonal' fun i => (W i).map (f i)

noncomputable def blockIncidenceCost (f : ∀ i, E i →+* D)
    (P Q : Matrix μ (Σ i, ι i) D) (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)) : ℕ :=
  Fintype.card (Σ i, ι i) - (∑ i, columnRank (W i)) +
    columnRank (fromCols (P * incidenceBlock f W) (Q * incidenceBlock f W))

theorem range_incidenceBlock_le_iff (f : ∀ i, E i →+* D)
    (V : ∀ i, Matrix (ι i) (Fin (n i)) (E i)) (W : ∀ i, Matrix (ι i) (Fin (m i)) (E i)) :
    range (mulVecRight (incidenceBlock f V)) ≤ range (mulVecRight (incidenceBlock f W)) ↔
      ∀ i, range (mulVecRight (V i)) ≤ range (mulVecRight (W i)) := by
  unfold incidenceBlock
  rw [range_blockDiagonal'_le_iff]
  simp only [range_map_le_iff_of_divisionRing]

omit [∀ i, Fintype (ι i)] in
theorem exists_incidenceBlock_sup (f : ∀ i, E i →+* D)
    (V : ∀ i, Matrix (ι i) (Fin (n i)) (E i)) (W : ∀ i, Matrix (ι i) (Fin (m i)) (E i)) :
    ∃ (l : I → ℕ) (U : ∀ i, Matrix (ι i) (Fin (l i)) (E i)),
      range (mulVecRight (incidenceBlock f U)) =
        range (mulVecRight (incidenceBlock f V)) ⊔ range (mulVecRight (incidenceBlock f W)) := by
  choose l U hu using fun i => exists_fin_matrix_range (fromCols (V i) (W i))
  refine ⟨l, U, ?_⟩
  have he (i) : range (mulVecRight ((U i).map (f i))) =
      range (mulVecRight (fromCols ((V i).map (f i)) ((W i).map (f i)))) := by
    have hh : (fromCols (V i) (W i)).map (f i) =
        fromCols ((V i).map (f i)) ((W i).map (f i)) := by
      ext a (b | b) <;> rfl
    rw [← hh]
    exact le_antisymm (range_map_le_of_range_le _ (hu i).le)
      (range_map_le_of_range_le _ (hu i).ge)
  unfold incidenceBlock
  rw [← range_blockDiagonal'_fromCols]
  exact le_antisymm ((range_blockDiagonal'_le_iff _ _).mpr fun i => (he i).le)
    ((range_blockDiagonal'_le_iff _ _).mpr fun i => (he i).ge)

theorem blockIncidenceCost_bound (f : ∀ i, E i →+* D)
    (P Q : Matrix μ (Σ i, ι i) D) (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)) :
    let S := range (mulVecRight (incidenceBlock f W))
    columnRank (P + Q) ≤ blockIncidenceCost f P Q W ∧
      (columnRank (P + Q) = blockIncidenceCost f P Q W ↔
        ker (mulVecRight (P + Q)) ≤ S ∧ S.map (mulVecRight Q) ≤ S.map (mulVecRight (P + Q))) := by
  let Y := incidenceBlock f W
  have hr : columnRank Y = ∑ i, columnRank (W i) := by
    unfold Y incidenceBlock
    rw [columnRank_blockDiagonal'_eq_sum]
    exact Finset.sum_congr rfl fun i _ => columnRank_map _ _
  have ht : columnRank Y ≤ Fintype.card (Σ i, ι i) := by
    rw [columnRank_eq_innerRank]
    exact innerRank_le_height Y
  obtain ⟨hl, he⟩ := columnRank_restriction (P + Q) Y
  have hb := columnRank_add_le_fromCols (P * Y) (Q * Y)
  rw [← Matrix.add_mul] at hb
  change columnRank (P + Q) ≤ blockIncidenceCost f P Q W ∧
    (columnRank (P + Q) = blockIncidenceCost f P Q W ↔
      ker (mulVecRight (P + Q)) ≤ range (mulVecRight Y) ∧
      (range (mulVecRight Y)).map (mulVecRight Q) ≤
        (range (mulVecRight Y)).map (mulVecRight (P + Q)))
  unfold blockIncidenceCost
  rw [← hr, ← he, ← LinearMap.range_comp, ← LinearMap.range_comp,
    ← mulVecRight_mul, ← mulVecRight_mul]
  change columnRank (P + Q) ≤ Fintype.card (Σ i, ι i) - columnRank Y +
    columnRank (fromCols (P * Y) (Q * Y)) ∧
    (columnRank (P + Q) = Fintype.card (Σ i, ι i) - columnRank Y +
      columnRank (fromCols (P * Y) (Q * Y)) ↔ _)
  refine ⟨by omega, fun h => ⟨by omega, ?_⟩, ?_⟩
  · have hq : range (mulVecRight (Q * Y)) ≤ range (mulVecRight (fromCols (P * Y) (Q * Y))) :=
      by rw [range_mulVecRight_fromCols]; exact le_sup_right
    have ha : range (mulVecRight ((P + Q) * Y)) ≤
        range (mulVecRight (fromCols (P * Y) (Q * Y))) := by
      classical
      refine (range_mulVecRight_le_iff _ _).mpr ⟨fromRows 1 1, ?_⟩
      rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, Matrix.add_mul]
    have heq := Submodule.eq_of_le_of_finrank_eq ha (by
      rw [← columnRank_eq_finrank_range, ← columnRank_eq_finrank_range]
      omega)
    exact hq.trans heq.ge
  · rintro ⟨hh, hq⟩
    obtain ⟨Z, hz⟩ := (range_mulVecRight_le_iff _ _).mp hq
    have hu := columnRank_fromCols_le_of_annihilator (P * Y) (Q * Y) (by
      intro L h
      rw [← Matrix.add_mul] at h
      rw [hz, ← Matrix.mul_assoc, h, Matrix.zero_mul])
    rw [← Matrix.add_mul] at hu
    omega

end B0192
