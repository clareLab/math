module

public import B0189.Haemers.CodeMatrices
public import B0189.Haemers.Degeneration

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

variable {G H : Graph} {m t : ℕ}

theorem fittingPencilDegeneration_of_matrices {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (U V : Fin G.n → ι → κ → ℂ)
    (hs : ∀ i j, ∑ v, U v i ⬝ᵥ V v j = if i = j then 1 else 0)
    (ho : ∀ v w, v ≠ w → G.rel v w → ∀ i j, U v i ⬝ᵥ V w j = 0) :
    IsFittingPencilDegeneration G (Fintype.card κ) (Fintype.card ι) 0 := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  let A := fun v i j => Polynomial.C (U v (e i) (f j))
  let B := fun w i j => Polynomial.C (V w (e i) (f j))
  have he (v w i j) :
      A v i ⬝ᵥ B w j = Polynomial.C (U v (e i) ⬝ᵥ V w (e j)) := by
    simp only [A, B, dotProduct, map_sum, map_mul]
    exact f.sum_comp (fun k => Polynomial.C (U v (e i) k) * Polynomial.C (V w (e j) k))
  refine ⟨A, B, 1, fun i j => ?_, fun i j => ?_, fun v w hvw hr i j => ?_⟩
  · rw [Matrix.one_apply]
    split <;> simp
  · simp only [he, ← map_sum, hs, e.injective.eq_iff, pow_zero, one_mul, Matrix.one_apply]
    split <;> simp
  · rw [he, ho _ _ hvw hr, map_zero]
    exact dvd_zero _

theorem fittingPencilDegeneration_of_code
    (hc : IdempotentCohomomorphism (edgeless m) (strongProduct G H))
    {M : Matrix (Fin H.n × Fin t) (Fin H.n × Fin t) ℂ} (hM : IsFittingMatrix H t M) :
    ∃ d : ℕ, 0 < d ∧ IsFittingPencilDegeneration G (M.rank * d) (m * (t * d)) 0 := by
  obtain ⟨d, hd, P, hP⟩ := hc
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  obtain ⟨U, V, hs, hv⟩ := exists_code_matrices hP X Y h ho
  refine ⟨d, hd, ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    fittingPencilDegeneration_of_matrices (G := G) U V hs hv

end B0189

end
