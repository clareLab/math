module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0163

open Matrix Module

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem exists_linearIndependent_col (A : Matrix m n K) {t : ℕ} (ht : t ≤ A.rank) :
    ∃ c : Fin t → n, LinearIndependent K (fun i => A.col (c i)) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have hfin : b.Finite := (Set.finite_range _).subset hbs
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan]
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe] at this
    exact this.symm
  let e : Fin t ↪ b :=
    (Fin.castLEEmb (by omega : t ≤ Fintype.card b)).trans (Fintype.equivFin b).symm.toEmbedding
  have hmem : ∀ x : b, ∃ j, A.col j = x := fun x => hbs x.2
  choose c hc using hmem
  refine ⟨fun i => c (e i), ?_⟩
  have h : (fun i => A.col (c (e i))) = ((↑) : b → (m → K)) ∘ e := by
    funext i
    exact hc (e i)
  rw [h]
  exact hli.comp e e.injective

theorem rank_le_iff_det_submatrix_eq_zero (A : Matrix m n K) (C : ℕ) :
    A.rank ≤ C ↔ ∀ (r : Fin (C + 1) → m) (c : Fin (C + 1) → n), (A.submatrix r c).det = 0 := by
  classical
  constructor
  · intro h r c
    by_contra hdet
    have h1 := rank_of_det_ne_zero hdet
    have h2 := rank_submatrix_le A r c
    rw [h1, Fintype.card_fin] at h2
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc⟩ := exists_linearIndependent_col A (t := C + 1) (by omega)
    have hBr : (A.submatrix id c).rank = C + 1 := by
      rw [rank_eq_finrank_span_cols]
      have hcol : (A.submatrix id c).col = fun i => A.col (c i) := by
        funext i j
        rfl
      rw [hcol, finrank_span_eq_card hc, Fintype.card_fin]
    have hBt : C + 1 ≤ (A.submatrix id c)ᵀ.rank := by
      rw [rank_transpose, hBr]
    obtain ⟨r, hr⟩ := exists_linearIndependent_col (A.submatrix id c)ᵀ hBt
    have hrow : (A.submatrix r c).row = fun i => (A.submatrix id c)ᵀ.col (r i) := by
      funext i j
      rfl
    have hunit : IsUnit (A.submatrix r c) := by
      rw [← linearIndependent_row_iff_isUnit, hrow]
      exact hr
    exact ((isUnit_iff_isUnit_det _).1 hunit).ne_zero (h r c)

end B0163
