module

public import B0069.InverseTheorem
public import B0069.ZModProduct.GowersNorm

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators

theorem coprime_factor_inverse_theorem : Statements.CoprimeFactorInverseTheorem := by
  intro n s hs m _ hcop A _ _ hA c D hc0 hc1 hD hinv f hf δ hδ hδf
  have hε₀ : δ ^ 2 ^ s ≤ ‖gowersInner s (fun _ => f)‖ := pow_le_norm_gowersAvg s f δ hδ hδf
  obtain ⟨P, hP, hPb⟩ := exists_pow_le_norm_gowersInner_phase hs m hcop A hA c hc0 hc1 D hD
    hinv f hf (δ ^ 2 ^ s) (by positivity) hε₀ (univ.erase (fun _ => false)) (notMem_erase _ _)
  have hcard : #(univ.erase (fun _ : Fin s => false)) = 2 ^ s - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp
  rw [hcard] at hPb
  obtain ⟨h, hh⟩ := exists_norm_expect_le (fun h : Fin s → (∀ i, A i) =>
    𝔼 x, cubeProduct (fun ω => if ω ∈ univ.erase (fun _ => false)
      then (fun x => ∏ i, (AddCircle.toCircle (-P ω i (x i)) : ℂ)) else f) x h)
  set Q : ∀ i, A i → UnitAddCircle := fun i a => ∑ ω ∈ univ.erase (fun _ => false),
    (-1 : ℤ) ^ #{j | ω j} • P ω i (a + cubeSum ω h i) with hQdef
  have hQ : ∀ i, IsPolynomialOfDegreeAtMost (s - 1) (Q i) :=
    fun i => IsPolynomialOfDegreeAtMost.sum _ fun ω _ => ((hP ω i).comp_add_right _).zsmul _
  refine ⟨Q, hQ, isPolynomialOfDegreeAtMost_sum_apply hQ, ?_⟩
  refine hPb.trans ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans ?_)
  rw [gowersInner, Finset.expect_comm]
  refine hh.trans (le_of_eq ?_)
  simp only [cubeProduct_phase, hQdef]

theorem zmod_product_phase : Statements.ZModProductPhase := by
  intro m _ f hf
  have hf' : f = fun z : ZMod m × ZMod (m + 1) => ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)) := by
    funext z
    rw [hf z, exp_eq_stdAddChar]
  subst hf'
  exact ⟨fun z => norm_stdAddChar m _, fun u v hu hv => norm_expect_stdAddChar_mul_le m u v hu hv,
    fun s hs => half_le_gowersNorm m s hs⟩

theorem cut_norm_exponent_lower_bound : Statements.CutNormExponentLowerBound := by
  intro m _ s hs C hC
  obtain ⟨u, v, hu, hv, huv⟩ := hC (fun z => ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)))
    (fun z => (norm_stdAddChar m _).le) (half_le_gowersNorm m s hs)
  have hle := huv.trans (norm_expect_stdAddChar_mul_le m u v hu hv)
  have h1 : (0 : ℝ) < (1 / 2) ^ C := Real.rpow_pos_of_pos (by norm_num) C
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) h1 hle
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h2
  have h3 : Real.logb 2 (2 / (m + 1)) = -Real.logb 2 ((m + 1) / 2) := by
    rw [← Real.logb_inv, inv_div]
  rw [h3] at h2
  linarith

end B0069
