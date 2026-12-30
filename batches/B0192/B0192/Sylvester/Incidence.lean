module

public import B0192.Sylvester.ColumnSpace
public import B0192.Sylvester.RowSeparation

@[expose] public section

namespace B0192

open Matrix LinearMap

variable {E D : Type*} [DivisionRing E] [DivisionRing D]
  {ι κ μ : Type*} [Fintype κ] [Fintype μ]

noncomputable def incidenceCost (e : E →+* D) (A B : Matrix ι κ D) (W : Matrix κ μ E) : ℕ :=
  Fintype.card κ - columnRank W +
    columnRank (fromCols (A * W.map e) (B * W.map e))

theorem incidenceCost_bound (e : E →+* D) (A B : Matrix ι κ D) (W : Matrix κ μ E) :
    columnRank A ≤ incidenceCost e A B W ∧
    (columnRank A = incidenceCost e A B W ↔
      ker (mulVecRight A) ≤ range (mulVecRight (W.map e)) ∧
      (range (mulVecRight (W.map e))).map (mulVecRight B) ≤
        (range (mulVecRight (W.map e))).map (mulVecRight A)) := by
  obtain ⟨hl, he⟩ := columnRank_restriction A (W.map e)
  rw [columnRank_map] at hl he
  have hw : columnRank W ≤ Fintype.card κ := by
    rw [columnRank_eq_innerRank]
    exact innerRank_le_height W
  have hb : columnRank (A * W.map e) ≤
      columnRank (fromCols (A * W.map e) (B * W.map e)) := by
    rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range, range_mulVecRight_fromCols]
    exact Submodule.finrank_mono le_sup_left
  have hc := columnRank_fromCols_eq_iff (A * W.map e) (B * W.map e)
  rw [mulVecRight_mul, mulVecRight_mul, range_comp, range_comp] at hc
  unfold incidenceCost
  rw [← he, ← hc]
  omega

theorem exists_greatest_incidence_minimizer (e : E →+* D) (A B : Matrix ι κ D)
    (hex : ∃ (n : ℕ) (W : Matrix κ (Fin n) E), columnRank A = incidenceCost e A B W) :
    ∃ (n : ℕ) (V : Matrix κ (Fin n) E), columnRank A = incidenceCost e A B V ∧
      ∀ (m : ℕ) (W : Matrix κ (Fin m) E), columnRank A = incidenceCost e A B W →
        range (mulVecRight W) ≤ range (mulVecRight V) := by
  let p (S : Submodule Eᵐᵒᵖ (κ → E)) :=
    ∃ (n : ℕ) (W : Matrix κ (Fin n) E), range (mulVecRight W) = S ∧
      columnRank A = incidenceCost e A B W
  have hp : ∃ (n : ℕ) (W : Matrix κ (Fin n) E), p (range (mulVecRight W)) := by
    obtain ⟨n, W, h⟩ := hex
    exact ⟨n, W, n, W, rfl, h⟩
  have hs : ∀ S T, p S → p T → p (S ⊔ T) := by
    rintro _ _ ⟨n, V, rfl, hv⟩ ⟨m, W, rfl, hw⟩
    obtain ⟨l, U, hu⟩ := exists_fin_matrix_range (fromCols V W)
    refine ⟨l, U, hu.trans (range_mulVecRight_fromCols V W), ?_⟩
    have hr := le_antisymm (range_map_le_of_range_le e hu.le) (range_map_le_of_range_le e hu.ge)
    have hmap : (fromCols V W).map e = fromCols (V.map e) (W.map e) := by
      ext i (j | j) <;> rfl
    rw [hmap, range_mulVecRight_fromCols] at hr
    rw [(incidenceCost_bound e A B _).2] at hv hw ⊢
    rw [hr, Submodule.map_sup, Submodule.map_sup]
    exact ⟨hv.1.trans le_sup_left, sup_le_sup hv.2 hw.2⟩
  obtain ⟨_, _, ⟨n, V, he, hv⟩, h⟩ := exists_greatest_matrix_range p hp hs
  refine ⟨n, V, hv, fun m W hw => ?_⟩
  rw [he]
  exact h m W ⟨m, W, rfl, hw⟩

theorem exists_least_incidence_minimizer [Fintype ι] (e : E →+* D) (A B : Matrix ι κ D)
    (h : ∀ (n : ℕ) (W : Matrix κ (Fin n) E) (Z : Matrix (Fin n) κ D),
      A * W.map e * Z = 0 → IndependentRowsOver e Z →
      ∀ Y : Matrix ι ι D, Y * (A * W.map e) = 0 → Y * (B * W.map e) = 0) :
    ∃ (n : ℕ) (W : Matrix κ (Fin n) E), columnRank A = incidenceCost e A B W ∧
      ∀ (m : ℕ) (V : Matrix κ (Fin m) E),
        ker (mulVecRight A) ≤ range (mulVecRight (V.map e)) →
          range (mulVecRight W) ≤ range (mulVecRight V) := by
  obtain ⟨X, hx, hk⟩ := exists_kernel_matrix A
  obtain ⟨n, W, Z, hz, _, hi⟩ := exists_scalar_factorization e X
  refine ⟨n, W, (incidenceCost_bound e A B W).2.mpr ⟨?_, ?_⟩, fun m V hv => ?_⟩
  · rw [← hk]
    exact (range_mulVecRight_le_iff _ _).mpr ⟨Z, hz⟩
  · rw [← range_comp, ← range_comp, ← mulVecRight_mul, ← mulVecRight_mul]
    apply (range_mulVecRight_le_iff _ _).mpr
    apply exists_mul_of_left_annihilator
    exact h n W Z (by rw [Matrix.mul_assoc, ← hz, hx]) hi
  · rw [← hk, hz] at hv
    exact hi.le_of_factorization W V hv

end B0192
