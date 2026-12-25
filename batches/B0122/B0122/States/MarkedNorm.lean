module

public import B0122.States.MarkedState

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

theorem star_ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    star ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

theorem star_markedVector_dotProduct {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ψ : (Fin 4 → Fin 2) → ℂ) :
    star (markedVector s ψ) ⬝ᵥ markedVector s ψ =
      ((1 - s : ℝ) : ℂ) + (s : ℂ) * (star ψ ⬝ᵥ ψ) := by
  have hs : ∀ j c, markerBranch s ψ j c ≠ 0 → c 0 = j := fun j c h =>
    (markerBranch_support s ψ j c h).1
  rw [markedVector, star_sum_dotProduct_sum_of_support _ _ hs hs, Fin.sum_univ_two]
  have e0 : markerBranch s ψ 0 = ((Real.sqrt (1 - s) : ℝ) : ℂ) • basisVector 0 := rfl
  have e1 : markerBranch s ψ 1 =
      ((Real.sqrt s : ℝ) : ℂ) • blockProduct markerBlock (markerFactor ψ) := rfl
  have hψ : star (ψ ∘ (configurationEquiv siteEquiv).symm) ⬝ᵥ
      (ψ ∘ (configurationEquiv siteEquiv).symm) = star ψ ⬝ᵥ ψ := by
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact (configurationEquiv siteEquiv).symm.sum_comp (fun c => star (ψ c) * ψ c)
  rw [e0, e1, star_smul, star_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, star_basisVector_dotProduct, dotProduct_blockProduct, Fintype.prod_bool]
  simp only [markerFactor, star_basisVector_dotProduct, one_mul, smul_eq_mul]
  rw [hψ, ← star_ofReal_sqrt_mul_self (by linarith : (0 : ℝ) ≤ 1 - s),
    ← star_ofReal_sqrt_mul_self hs0]
  ring

theorem star_markedCubeRootVector_dotProduct {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool) :
    star (markedCubeRootVector s σ) ⬝ᵥ markedCubeRootVector s σ = 1 := by
  rw [markedCubeRootVector, star_markedVector_dotProduct hs0 hs1,
    star_cubeRootVector_dotProduct (signedCubeRoot_sq_add_add_one σ) (star_signedCubeRoot σ)
      cubeRootNormalization_sq star_cubeRootNormalization]
  push_cast
  ring

end B0122
