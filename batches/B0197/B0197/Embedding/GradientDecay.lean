module

public import B0197.Embedding.GradientContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem tendsto_integral_tail (hk : 0 < k) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    Tendsto (fun R : ℝ => ∫ z, {z : Heis k | R < heisDist 1 z}.indicator (fun z => f z ^ 2) z)
      atTop (𝓝 0) := by
  have : Fact (0 < k) := ⟨hk⟩
  have hcont : Continuous fun z : Heis k => heisDist 1 z := continuous_const.dist continuous_id
  have hint : Integrable (fun z => f z ^ 2) volume := (Lp.memLp f).integrable_sq
  have hb : ∀ (R : ℝ) (z : Heis k),
      ‖{z : Heis k | R < heisDist 1 z}.indicator (fun z => f z ^ 2) z‖ ≤ f z ^ 2 := by
    intro R z
    rw [Real.norm_eq_abs]
    by_cases h : R < heisDist 1 z
    · rw [Set.indicator_of_mem (show z ∈ {z : Heis k | R < heisDist 1 z} from h),
        abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact sq_nonneg _
  have key := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
    (F := fun (R : ℝ) (z : Heis k) =>
      {z : Heis k | R < heisDist 1 z}.indicator (fun z => f z ^ 2) z)
    (f := fun _ => (0 : ℝ)) (fun z => f z ^ 2)
    (Eventually.of_forall fun R => (hint.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const hcont.measurable)))
    (Eventually.of_forall fun R => Eventually.of_forall fun z => hb R z) hint
    (Eventually.of_forall fun z => tendsto_const_nhds.congr'
      ((eventually_ge_atTop (heisDist 1 z)).mono
        fun R hR => (Set.indicator_of_notMem (not_lt.2 hR) _).symm))
  simpa using key

theorem mul_le_of_amgm {t u w : ℝ} (ht : 0 < t) :
    u * w ≤ (t * u ^ 2 + t⁻¹ * w ^ 2) / 2 := by
  have ht0 : t ≠ 0 := ht.ne'
  have e : t⁻¹ * (t * u - w) ^ 2 = t * u ^ 2 - 2 * (u * w) + t⁻¹ * w ^ 2 := by
    field_simp
    ring
  have := mul_nonneg (inv_pos.2 ht).le (sq_nonneg (t * u - w))
  linarith

theorem tendsto_integral_bumpDerivAt_cocompact (hk : 0 < k) (j : ℤ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    Tendsto (fun x : Heis k => ∫ z, bumpDerivAt j x p z * f z) (cocompact (Heis k)) (𝓝 0) := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨L, hL0, hL⟩ := horizontalDeriv_bump_le (k := k)
  have hr := scale_pos j
  have hr8 : 0 < scale j / 8 := by positivity
  have hcont : Continuous fun z : Heis k => heisDist 1 z := continuous_const.dist continuous_id
  set C := (scale j)⁻¹ ^ (k + 1) * ((scale j)⁻¹ * (L * horizNorm p)) with hCdef
  set V := volume.real (Metric.closedBall (1 : Heis k) (scale j / 8)) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ C ^ 2 * V := mul_nonneg (sq_nonneg C) hV
  rw [Metric.tendsto_nhds]
  intro ε hε
  set t := ε / (C ^ 2 * V + 1) with htdef
  have ht : 0 < t := div_pos hε (by linarith)
  have htA : t * (C ^ 2 * V) < ε := by
    rw [htdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    ((tendsto_integral_tail hk f).eventually (gt_mem_nhds (mul_pos ht hε)))
  have hR := hR₁ R₁ le_rfl
  set T := {z : Heis k | R₁ < heisDist 1 z} with hTdef
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hcont.measurable
  refine mem_cocompact.2 ⟨Metric.closedBall 1 (R₁ + scale j / 8), isCompact_closedBall _ _,
    fun x hx => ?_⟩
  have hx' : R₁ + scale j / 8 < heisDist 1 x := lt_of_not_ge fun h => hx (by
    rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm]
    exact h)
  have hpt : ∀ z, |bumpDerivAt j x p z * f z| ≤
      (t * bumpDerivAt j x p z ^ 2 + t⁻¹ * T.indicator (fun z => f z ^ 2) z) / 2 := by
    intro z
    by_cases hz : scale j / 8 ≤ heisDist z x
    · rw [bumpDerivAt_eq_zero hk p hz, zero_mul, abs_zero]
      have h0 : 0 ≤ T.indicator (fun z => f z ^ 2) z :=
        Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
      have h1 : 0 ≤ t⁻¹ := (inv_pos.2 ht).le
      nlinarith
    · have hzT : z ∈ T := by
        show R₁ < heisDist 1 z
        have := heisDist_triangle hk 1 z x
        linarith
      rw [Set.indicator_of_mem hzT, abs_mul]
      have key := mul_le_of_amgm (u := |bumpDerivAt j x p z|) (w := |f z|) ht
      simpa only [sq_abs] using key
  have hint1 : Integrable (fun z => bumpDerivAt j x p z ^ 2) volume :=
    (memLp_bumpDerivAt j x p).integrable_sq
  have hint2 : Integrable (T.indicator fun z => f z ^ 2) volume :=
    (Lp.memLp f).integrable_sq.indicator hTm
  have hbound : |∫ z, bumpDerivAt j x p z * f z| ≤
      (t * (∫ z, bumpDerivAt j x p z ^ 2) + t⁻¹ * (∫ z, T.indicator (fun z => f z ^ 2) z)) / 2 := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ z, |bumpDerivAt j x p z * f z| ≤
          ∫ z, (t * bumpDerivAt j x p z ^ 2 + t⁻¹ * T.indicator (fun z => f z ^ 2) z) / 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
            (((hint1.const_mul t).add (hint2.const_mul t⁻¹)).div_const 2)
            (Eventually.of_forall hpt)
      _ = (t * (∫ z, bumpDerivAt j x p z ^ 2) +
          t⁻¹ * (∫ z, T.indicator (fun z => f z ^ 2) z)) / 2 := by
          rw [integral_div, integral_add (hint1.const_mul t) (hint2.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  have hsq : ∫ z, bumpDerivAt j x p z ^ 2 ≤ C ^ 2 * V := by
    have hfin : volume (Metric.closedBall x (scale j / 8)) < ⊤ := measure_closedBall_lt_top
    have hpt2 : ∀ z, bumpDerivAt j x p z ^ 2 ≤
        (Metric.closedBall x (scale j / 8)).indicator (fun _ => C ^ 2) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall x (scale j / 8)
      · rw [Set.indicator_of_mem hz, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_bumpDerivAt_le hL j x p z) 2
      · rw [Set.indicator_of_notMem hz]
        have hz' : scale j / 8 < heisDist z x := lt_of_not_ge fun h => hz (by
          rw [Metric.mem_closedBall, dist_eq_heisDist]
          exact h)
        rw [bumpDerivAt_eq_zero hk p hz'.le]
        simp
    have hint3 : Integrable ((Metric.closedBall x (scale j / 8)).indicator fun _ => C ^ 2)
        volume :=
      (integrableOn_const hfin.ne).integrable_indicator measurableSet_closedBall
    have hvol : volume.real (Metric.closedBall x (scale j / 8)) = V := by
      rw [hVdef, measureReal_def, measureReal_def, volume_closedBall_eq hr8 x,
        volume_closedBall_eq hr8 1]
    calc ∫ z, bumpDerivAt j x p z ^ 2 ≤
          ∫ z, (Metric.closedBall x (scale j / 8)).indicator (fun _ => C ^ 2) z :=
          integral_mono hint1 hint3 hpt2
      _ = C ^ 2 * V := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, hvol, mul_comm]
  have h3 : t⁻¹ * ∫ z, T.indicator (fun z => f z ^ 2) z < ε := by
    calc t⁻¹ * ∫ z, T.indicator (fun z => f z ^ 2) z < t⁻¹ * (t * ε) :=
          mul_lt_mul_of_pos_left hR (inv_pos.2 ht)
      _ = ε := by field_simp
  have h4 : t * ∫ z, bumpDerivAt j x p z ^ 2 ≤ t * (C ^ 2 * V) :=
    mul_le_mul_of_nonneg_left hsq ht.le
  show dist (∫ z, bumpDerivAt j x p z * f z) 0 < ε
  rw [Real.dist_eq, sub_zero]
  linarith

theorem tendsto_synthesisDeriv_cocompact (hk : 0 < k) (a : Test k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Tendsto (fun x : Heis k => synthesisDeriv a x p) (cocompact (Heis k)) (𝓝 0) := by
  have h := tendsto_finsetSum a.support fun j _ =>
    (tendsto_integral_bumpDerivAt_cocompact hk j p (a j)).const_mul (scale j)
  simp only [mul_zero, Finset.sum_const_zero] at h
  unfold synthesisDeriv Finsupp.sum
  exact h

end

end B0197
