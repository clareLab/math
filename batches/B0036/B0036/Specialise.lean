module

public import B0036.Marginal

@[expose] public section

namespace B0036

open Matrix Function B0031.Statements B0036.Statements
open scoped ComplexOrder

private abbrev partiesAB : Finset (Fin 4) := {0, 1}

private abbrev partiesAC : Finset (Fin 4) := {0, 2}

private theorem distinct_fin4 : Distinct (0 : Fin 4) 1 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem placeN_bijective_fin4 {n : ℕ} :
    Bijective (placeN (0 : Fin 4) 1 2 3 (n := n)) := by
  have hall : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨placeN_injective distinct_fin4, fun x => ⟨readN 0 1 2 3 x, funext fun k => ?_⟩⟩
  refine (supported_iff 0 1 2 3 (x k)).mp fun i h0 h1 h2 h3 => ?_
  rcases hall i with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3

private theorem submatrix_read_place {κ : Type} [DecidableEq κ] {a b c d : κ}
    (h : Distinct a b c d) {n : ℕ} (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    (σ.submatrix (readN a b c d) (readN a b c d)).submatrix (placeN a b c d)
      (placeN a b c d) = σ := by
  ext w w'
  simp only [Matrix.submatrix_apply, readN_placeN h]

theorem specialises (H : CrossingMarginals) : NoSimultaneousSmoothing := by
  intro n σ hσ htr hyp
  have h := distinct_fin4
  have hbij := placeN_bijective_fin4 (n := n)
  have key := submatrix_read_place h σ
  have hτ := hσ.submatrix (readN (0 : Fin 4) 1 2 3 (n := n))
  have htrτ : (σ.submatrix (readN (0 : Fin 4) 1 2 3) (readN 0 1 2 3)).trace.re ≤ 1 := by
    have h1 := trace_submatrix_eq (σ.submatrix (readN (0 : Fin 4) 1 2 3) (readN 0 1 2 3)) hbij
    rw [key] at h1
    rw [← h1]
    exact htr
  have heS := cut_eq_of_bij partiesAB (σ.submatrix (readN (0 : Fin 4) 1 2 3) (readN 0 1 2 3))
    (by decide) (by decide) (by decide) (by decide)
    (place_cutAB h (S := partiesAB) (by decide) (by decide) (by decide) (by decide))
  have heT := cut_eq_of_bij partiesAC (σ.submatrix (readN (0 : Fin 4) 1 2 3) (readN 0 1 2 3))
    (by decide) (by decide) (by decide) (by decide)
    (place_cutAC h (T := partiesAC) (by decide) (by decide) (by decide) (by decide))
  rw [key] at heS heT
  have hiS := inN_bijective (n := n) partiesAB (x := 0) (y := 1) (by decide) (by decide)
    (by decide) (by decide)
  have hiT := inN_bijective (n := n) partiesAC (x := 0) (y := 2) (by decide) (by decide)
    (by decide) (by decide)
  have hmS := marginalOn_posSemidef partiesAB hτ
  have hmT := marginalOn_posSemidef partiesAC hτ
  have := H (Fin 4) 0 1 2 3 partiesAB partiesAC (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) n _ hτ htrτ (by
      rcases hyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rw [← purity_submatrix_eq hmS.isHermitian hiS, heS]
          exact h1
        · rw [← purity_submatrix_eq hmT.isHermitian hiT, heT]
          exact h2
      · refine Or.inr ⟨operator_back hiS ?_, operator_back hiT ?_⟩
        · rw [heS]
          exact h1
        · rw [heT]
          exact h2)
  rw [overlap_eq h, key] at this
  exact this

end B0036
