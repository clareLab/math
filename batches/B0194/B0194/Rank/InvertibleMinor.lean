module

public import B0194.Rank.RowCoordinates
public import B0194.Rank.InvertibleSum
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public noncomputable section

namespace B0194

open Module Matrix

variable {D R : Type*} [DivisionRing D] [Ring R] {m n : ℕ}

theorem exists_invertible_minor (A : Mat D m n) :
    ∃ (r : ℕ) (f : Fin r → Fin m) (g : Fin r → Fin n),
      r = rowRank A ∧ IsUnit (A.submatrix f g) := by
  obtain ⟨ι, a, ha, he, hi⟩ := exists_linearIndependent' D A
  let := Fintype.ofInjective a ha
  have hc : rowRank A = Fintype.card ι := by
    rw [rowRank, ← he, finrank_span_eq_card hi]
  let e := (Fintype.equivFin ι).symm
  let f := a ∘ e
  have hr : rowRank (A.submatrix f id) = Fintype.card ι := by
    change finrank D (Submodule.span D (Set.range ((A ∘ a) ∘ e))) = _
    rw [finrank_span_eq_card (hi.comp e e.injective), Fintype.card_fin]
  obtain ⟨r, g, B, h, hB⟩ := exists_column_selection (A.submatrix f id)
  rw [hr] at h
  subst r
  refine ⟨_, f, g, hc.symm, isUnit_of_le_rowRank ?_⟩
  have ht := (rowRank_mul_le B (A.submatrix f g)).2
  have hb : B * A.submatrix f g = 1 := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.submatrix_submatrix] at hB
    exact hB
  rwa [hb, rowRank_one, Fintype.card_fin] at ht

theorem le_rank_of_invertible (φ : R →+* D) (p : SylvesterRank R)
    (hu : ∀ n (B : Mat R n n), IsUnit (B.map φ) → p.rank B = n)
    (A : Mat R m n) : (rowRank (A.map φ) : ℝ) ≤ p.rank A := by
  obtain ⟨r, f, g, hr, h⟩ := exists_invertible_minor (A.map φ)
  rw [← hr, ← hu r (A.submatrix f g) h]
  exact p.rank_submatrix_le _ _ _

theorem SylvesterRank.rank_of_isUnit (p : SylvesterRank R) (A : Mat R n n)
    (h : IsUnit A) : p.rank A = n := by
  obtain ⟨B, he, _⟩ := isUnit_iff_exists.mp h
  have hl := p.rank_mul_le_left A B
  rw [he, p.rank_one_eq] at hl
  exact le_antisymm (p.rank_le_width A) hl

end B0194
