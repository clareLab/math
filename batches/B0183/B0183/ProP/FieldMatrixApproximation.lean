module

public import B0183.ProP.FiniteMatrixApproximation
public import B0183.Series.IntegralMinor

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Series

universe u v w

def FieldMatrixApproximation : Prop :=
  ∀ (k : Type u) [Field k] (X : Type w) [Fintype X] (n : ℕ), 2 ≤ n →
    ∀ F : Mat (Series k X) n n, innerRank F = n →
      ∀ ε : ℝ, 0 < ε →
        ∃ (m l : ℕ) (ψ : Series k X →+* Mat k m m),
          (∀ s, ψ (C s) = s • 1) ∧
          (∀ f, (∀ w : List X, w.length < l → f.coeff w = 0) → ψ f = 0) ∧
          ((n : ℝ) - ε) * m < (matrixEvaluation ψ F).rank

theorem finiteMatrixApproximation_of_field (h : FieldMatrixApproximation.{u, w}) :
    FiniteMatrixApproximation.{u, w} := by
  intro p _ R _ _ _ _ _ hp X _ n hn F hr ε hε _
  let K := FractionRing R
  let A := F.map (mapRingHom (algebraMap R K))
  have ha : innerRank A = n := (innerRank_map_eq (K := K) F).trans hr
  obtain ⟨m, l, ψ, hψ, hl, hq⟩ := h K X n hn A ha ε hε
  obtain ⟨i, j, hd⟩ := exists_det_submatrix_ne_zero (matrixEvaluation ψ A) le_rfl
  obtain ⟨ρ, i', j', hρ, hρ', hd'⟩ := exists_integral_minor F ψ hψ l hl i j hd
  exact ⟨m, _, ρ, l, i', j', hρ, hρ', hq, hd'⟩

theorem freeRankLimit_of_fieldMatrixApproximation (h : FieldMatrixApproximation.{u, w}) :
    Statements.FreeRankLimit.{u, v, w} :=
  freeRankLimit_of_finiteMatrixApproximation (finiteMatrixApproximation_of_field h)

end B0183
