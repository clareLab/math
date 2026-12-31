module

public import B0197.Kernel.Energy
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

theorem eq_zero_of_horizNorm_eq_zero {p : (Fin k → ℝ) × (Fin k → ℝ)} (h : horizNorm p = 0) :
    p = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 := abs_fst_le_horizNorm p i
    rw [h] at h1
    exact abs_nonpos_iff.1 h1
  · have h1 := abs_snd_le_horizNorm p i
    rw [h] at h1
    exact abs_nonpos_iff.1 h1

theorem exists_horizontalDeriv_bump_ne_zero (hk : 0 < k) {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ≠ 0) : ∃ g : Heis k, horizontalDeriv (bump k) g p ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  set f : ℝ → ℝ := fun t => bump k (1 * horiz (t • p))
  have hder : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h1 := hasDerivAt_comp_mul_horiz_of_zero (f := bump k)
      (D := fun g => horizontalDeriv (bump k) g p) (g := 1)
      (fun g' => hasDerivAt_comp_mul_horiz_zero (differentiable_coordRep_bump (coordEquiv k g')))
      t
    rwa [h] at h1
  have hconst := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
    (fun t => (hder t).deriv)
  have hpos : 0 < horizNorm p := lt_of_le_of_ne (horizNorm_nonneg p)
    (fun h0 => hp (eq_zero_of_horizNorm_eq_zero h0.symm))
  set t := 1 / horizNorm p
  have h1 : f t = 0 := by
    by_contra hne
    have h2 := heisDist_lt_of_bump_ne_zero hk hne
    have h3 := horizNorm_le_heisDist hk (1 * horiz (t • p))
    have h4 : hproj (1 * horiz (t • p)) = t • p := by
      rw [one_mul]
      rfl
    have ht : t * horizNorm p = 1 := by
      show 1 / horizNorm p * horizNorm p = 1
      rw [one_div_mul_cancel hpos.ne']
    rw [h4, horizNorm_smul, abs_of_pos (by positivity)] at h3
    linarith
  have h0 : f 0 = 1 := by
    simp only [f, zero_smul, horiz_zero, mul_one]
    exact bump_one
  linarith [hconst t 0]

theorem derivKernel_one_pos (hk : 0 < k) {p : (Fin k → ℝ) × (Fin k → ℝ)} (hp : p ≠ 0) :
    0 < derivKernel 1 p p := by
  obtain ⟨g, hg⟩ := exists_horizontalDeriv_bump_ne_zero hk hp
  have e : (fun w : Heis k => horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * 1) p) =
      fun w => (fun e => derivCoord p e * derivCoord p e) (coordMeasurableEquiv k w) := by
    funext w
    rw [mul_one]
    rfl
  have hint : ∫ w : Heis k, horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * 1) p =
      ∫ e, derivCoord p e * derivCoord p e := by
    rw [e]
    exact measurePreserving_coord.integral_comp (coordMeasurableEquiv k).measurableEmbedding
      (fun e => derivCoord p e * derivCoord p e)
  rw [derivKernel, hint]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := coordEquiv k g)
    ((contDiff_derivCoord p).continuous.mul (contDiff_derivCoord p).continuous)
    (hasCompactSupport_derivCoord p).mul_right (fun e => mul_self_nonneg _) (mul_self_ne_zero.2 hg)

theorem layerKernel_self_pos (hk : 0 < k) (j : ℤ) (x : Heis k) {e : HorizontalSpace k}
    (he : e ≠ 0) : 0 < layerKernel j x x e e := by
  have h : (horizontalEquiv k).symm e ≠ 0 := fun h0 =>
    he (by rw [← (horizontalEquiv k).apply_symm_apply e, h0, map_zero])
  rw [layerKernel_self]
  exact derivKernel_one_pos hk h

end

end B0197
