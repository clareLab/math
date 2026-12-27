module

public import B0155.Chain.Symmetry

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem prod_update_apply {k : ℕ} (φ : Fin k → Fin n → ℝ) (x : Fin k → Fin n) (ν : Fin k)
    (z : Fin n) :
    ∏ μ, φ μ (Function.update x ν z μ) = φ ν z * ∏ μ ∈ univ.erase ν, φ μ (x μ) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ ν), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun μ hμ => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]

theorem generator_independentWalksRates_mulVec_prod {k : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin k → Fin n → ℝ) (c : Fin k → ℝ) (hφ : ∀ ν, generator w *ᵥ φ ν = c ν • φ ν) :
    generator (independentWalksRates k w) *ᵥ (fun y => ∏ ν, φ ν (y ν)) =
      (∑ ν, c ν) • fun y => ∏ ν, φ ν (y ν) := by
  funext x
  rw [generator_independentWalksRates_mulVec, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : ∑ r, w (x ν) r * (φ ν (x ν) - φ ν r) = c ν * φ ν (x ν) :=
    (generator_mulVec_apply w (φ ν) (x ν)).symm.trans (congrFun (hφ ν) (x ν))
  have h2 : ∀ z, w (x ν) z * (∏ μ, φ μ (x μ) - ∏ μ, φ μ (Function.update x ν z μ)) =
      w (x ν) z * (φ ν (x ν) - φ ν z) * ∏ μ ∈ univ.erase ν, φ μ (x μ) := by
    intro z
    rw [prod_update_apply, ← Finset.mul_prod_erase _ (fun μ => φ μ (x μ)) (mem_univ ν)]
    ring
  simp only [h2]
  rw [← Finset.sum_mul, h1, ← Finset.mul_prod_erase _ (fun μ => φ μ (x μ)) (mem_univ ν)]
  ring

theorem transitionMatrix_independentWalksRates_mulVec_prod_sum {k : ℕ}
    (w : Matrix (Fin n) (Fin n) ℝ) {J : Type} [Fintype J] [DecidableEq J] (φ : J → Fin n → ℝ)
    (c : J → ℝ) (hφ : ∀ j, generator w *ᵥ φ j = c j • φ j) (t : ℝ) :
    transitionMatrix (generator (independentWalksRates k w)) t *ᵥ
        (fun y => ∏ ν, ∑ j, φ j (y ν)) =
      fun y => ∏ ν, ∑ j, Real.exp (-c j * t) * φ j (y ν) := by
  have h1 : (fun y : Fin k → Fin n => ∏ ν, ∑ j, φ j (y ν)) =
      ∑ f : Fin k → J, fun y => ∏ ν, φ (f ν) (y ν) := by
    funext y
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply]
  rw [h1, Matrix.mulVec_sum]
  funext y
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [transitionMatrix_mulVec (generator_independentWalksRates_mulVec_prod w (fun ν => φ (f ν))
    (fun ν => c (f ν)) fun ν => hφ (f ν)), Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]

end

end B0155
