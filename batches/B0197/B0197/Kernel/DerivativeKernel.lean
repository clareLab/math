module

public import B0197.Kernel.LayerTransform
public import B0197.Heis.SmoothLipschitz

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

theorem continuous_mul_right_heis (u : Heis k) : Continuous fun w : Heis k => w * u := by
  refine continuous_of_coord ?_
  show Continuous fun w : Heis k => (((w.x + u.x, w.y + u.y),
    w.t + u.t + symp w.x w.y u.x u.y / 2) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  have hx := continuous_x (k := k)
  have hy := continuous_y (k := k)
  have ht := continuous_t (k := k)
  unfold symp
  fun_prop

def layerVector (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    Lp ℝ 2 (volume : Measure (Heis k)) :=
  scale j • bumpDerivL2 j x ((horizontalEquiv k).symm e)

theorem inner_layerField (hk : 0 < k) (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k)))
    (x : Heis k) (e : HorizontalSpace k) :
    inner ℝ (layerField hk j b x) e = inner ℝ (layerVector j x e) b := by
  have h := inner_layerField_apply hk j b x ((horizontalEquiv k).symm e)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, layerVector, real_inner_smul_left]

def derivKernel (u : Heis k) (p q : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ :=
  ∫ w, horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q

theorem chart_eq_chart_mul (r : ℝ) (x y z : Heis k) :
    chart r y z = chart r x z * dilation r⁻¹ (x⁻¹ * y) := by
  rw [chart, chart, ← dilation_mul]
  congr 1
  group

theorem continuous_derivKernel_integrand (u : Heis k) (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    Continuous fun w : Heis k =>
      horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q :=
  (continuous_horizontalDeriv_bump p).mul
    ((continuous_horizontalDeriv_bump q).comp (continuous_mul_right_heis u))

theorem inner_bumpDerivL2_bumpDerivL2 (j : ℤ) (x y : Heis k)
    (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    inner ℝ (bumpDerivL2 j x p) (bumpDerivL2 j y q) =
      (scale j)⁻¹ ^ 2 * derivKernel (dilation (scale j)⁻¹ (x⁻¹ * y)) p q := by
  have hr := scale_pos j
  set u := dilation (scale j)⁻¹ (x⁻¹ * y)
  rw [bumpDerivL2, bumpDerivL2, inner_toLp]
  have e : (fun z => bumpDerivAt j x p z * bumpDerivAt j y q z) = fun z => (scale j)⁻¹ ^ 2 *
      ((scale j)⁻¹ ^ (2 * k + 2) * (fun w => horizontalDeriv (bump k) w p *
        horizontalDeriv (bump k) (w * u) q) (chart (scale j) x z)) := by
    funext z
    simp only [bumpDerivAt]
    rw [chart_eq_chart_mul (scale j) x y z]
    ring
  rw [e, integral_const_mul, integral_const_mul,
    integral_comp_chart hr x (continuous_derivKernel_integrand u p q).aestronglyMeasurable,
    ← mul_assoc ((scale j)⁻¹ ^ (2 * k + 2)), ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul,
    derivKernel]

theorem inner_layerVector (j : ℤ) (x y : Heis k) (e e' : HorizontalSpace k) :
    inner ℝ (layerVector j x e) (layerVector j y e') =
      derivKernel (dilation (scale j)⁻¹ (x⁻¹ * y)) ((horizontalEquiv k).symm e)
        ((horizontalEquiv k).symm e') := by
  have hr := scale_pos j
  rw [layerVector, layerVector, real_inner_smul_left, real_inner_smul_right,
    inner_bumpDerivL2_bumpDerivL2, ← mul_assoc, ← mul_assoc, ← sq, ← mul_pow,
    mul_inv_cancel₀ hr.ne', one_pow, one_mul]

theorem derivKernel_eq_zero (hk : 0 < k) {u : Heis k} (hu : 1 / 4 ≤ heisDist 1 u)
    (p q : (Fin k → ℝ) × (Fin k → ℝ)) : derivKernel u p q = 0 := by
  rw [derivKernel]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
  by_cases h1 : 1 / 8 ≤ heisDist 1 w
  · show horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q = 0
    rw [horizontalDeriv_bump_eq_zero hk h1, zero_apply, zero_mul]
  by_cases h2 : 1 / 8 ≤ heisDist 1 (w * u)
  · show horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q = 0
    rw [horizontalDeriv_bump_eq_zero hk h2, zero_apply, mul_zero]
  exfalso
  have h3 : heisDist 1 u ≤ heisDist w 1 + heisDist 1 (w * u) := by
    have := heisDist_triangle hk w 1 (w * u)
    rwa [show heisDist w (w * u) = heisDist 1 u by
      rw [← heisDist_mul_left w 1 u, mul_one]] at this
  rw [heisDist_comm w 1] at h3
  linarith

def derivCoord (q : (Fin k → ℝ) × (Fin k → ℝ)) (e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) : ℝ :=
  fderiv ℝ (bumpCoord k) e (q, symp e.1.1 e.1.2 q.1 q.2 / 2)

theorem horizontalDeriv_bump_eq_derivCoord (g : Heis k) (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizontalDeriv (bump k) g q = derivCoord q (coordEquiv k g) := rfl

theorem contDiff_derivCoord (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    ContDiff ℝ 1 (derivCoord (k := k) q) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (bumpCoord k)) :=
    ((bumpCoord k).contDiff (n := 2)).fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 fun e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ =>
      (q, symp e.1.1 e.1.2 q.1 q.2 / 2) := by
    unfold symp
    fun_prop
  exact h1.clm_apply h2

theorem hasCompactSupport_derivCoord (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    HasCompactSupport (derivCoord (k := k) q) := by
  refine ((bumpCoord k).hasCompactSupport.fderiv ℝ).mono' fun e he => subset_tsupport _ ?_
  intro h0
  apply he
  show fderiv ℝ (bumpCoord k) e _ = 0
  rw [h0]
  rfl

theorem exists_horizontalDeriv_bump_lipschitz (hk : 0 < k) (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g g' : Heis k,
      |horizontalDeriv (bump k) g' q - horizontalDeriv (bump k) g q| ≤ M * heisDist g g' := by
  obtain ⟨M, hM0, hM⟩ := exists_lipschitz_of_contDiff hk (contDiff_derivCoord (k := k) q)
    (hasCompactSupport_derivCoord q)
  refine ⟨M, hM0, fun g g' => ?_⟩
  rw [horizontalDeriv_bump_eq_derivCoord, horizontalDeriv_bump_eq_derivCoord, ← Real.norm_eq_abs]
  exact hM g g'

theorem hasCompactSupport_horizontalDeriv_bump (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    HasCompactSupport fun w : Heis k => horizontalDeriv (bump k) w p :=
  (hasCompactSupport_derivCoord p).comp_homeomorph (coordHomeomorph k)

theorem integrable_horizontalDeriv_bump (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Integrable (fun w : Heis k => horizontalDeriv (bump k) w p) volume := by
  have : Fact (0 < k) := ⟨hk⟩
  exact (continuous_horizontalDeriv_bump p).integrable_of_hasCompactSupport
    (hasCompactSupport_horizontalDeriv_bump p)

theorem integrable_derivKernel_integrand (hk : 0 < k) (u : Heis k)
    (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    Integrable (fun w : Heis k =>
      horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q) volume := by
  have : Fact (0 < k) := ⟨hk⟩
  exact (continuous_derivKernel_integrand u p q).integrable_of_hasCompactSupport
    (hasCompactSupport_horizontalDeriv_bump p).mul_right

theorem exists_derivKernel_lipschitz (hk : 0 < k) (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u u' : Heis k,
      |derivKernel u' p q - derivKernel u p q| ≤ A * heisDist u u' := by
  obtain ⟨M, hM0, hM⟩ := exists_horizontalDeriv_bump_lipschitz hk q
  set N := ∫ w, |horizontalDeriv (bump k) w p|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  refine ⟨N * M, mul_nonneg hN hM0, fun u u' => ?_⟩
  rw [derivKernel, derivKernel, ← integral_sub (integrable_derivKernel_integrand hk u' p q)
    (integrable_derivKernel_integrand hk u p q)]
  calc |∫ w, (horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u') q -
        horizontalDeriv (bump k) w p * horizontalDeriv (bump k) (w * u) q)| ≤
        ∫ w, |horizontalDeriv (bump k) w p| * (M * heisDist u u') := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_horizontalDeriv_bump hk p).abs.mul_const _) (ae_of_all _ fun w => ?_))
        dsimp only
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h := hM (w * u) (w * u')
        rwa [heisDist_mul_left] at h
    _ = N * M * heisDist u u' := by
        rw [integral_mul_const]
        ring

end

end B0197
