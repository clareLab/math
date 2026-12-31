module

public import B0197.Embedding.Gradient

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem continuous_dilation (c : ℝ) : Continuous (dilation c : Heis k → Heis k) := by
  refine continuous_of_coord ?_
  have hx := continuous_x (k := k)
  have hy := continuous_y (k := k)
  have ht := continuous_t (k := k)
  show Continuous fun g : Heis k => (((c • g.x, c • g.y), c ^ 2 * g.t) :
    ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  fun_prop

theorem continuous_chart_left (r : ℝ) (z : Heis k) : Continuous fun x : Heis k => chart r x z :=
  (continuous_dilation r⁻¹).comp (continuous_mul_left_heis z⁻¹)

theorem abs_bumpDerivAt_le {L : ℝ}
    (hL : ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
      ‖horizontalDeriv (bump k) g p‖ ≤ L * horizNorm p)
    (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (z : Heis k) :
    |bumpDerivAt j x p z| ≤ (scale j)⁻¹ ^ (k + 1) * ((scale j)⁻¹ * (L * horizNorm p)) := by
  have hr := scale_pos j
  rw [bumpDerivAt, abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hr) _),
    abs_of_pos (inv_pos.2 hr)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.le.trans (hL _ p)) (inv_nonneg.2 hr.le))
    (pow_nonneg (inv_nonneg.2 hr.le) _)

theorem continuous_integral_bumpDerivAt (hk : 0 < k) (j : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    Continuous fun x : Heis k => ∫ z, bumpDerivAt j x p z * f z := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨L, hL0, hL⟩ := horizontalDeriv_bump_le (k := k)
  set C := (scale j)⁻¹ ^ (k + 1) * ((scale j)⁻¹ * (L * horizNorm p)) with hCdef
  rw [continuous_iff_continuousAt]
  intro x₀
  set S := Metric.closedBall x₀ (scale j / 8 + 1)
  have hSfin : volume S < ⊤ := measure_closedBall_lt_top
  have hbound_int : Integrable (S.indicator fun z => C * ‖f z‖) volume := by
    have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
    have h1 : Integrable (fun z => f z) (volume.restrict S) :=
      ((Lp.memLp f).restrict S).integrable one_le_two
    exact IntegrableOn.integrable_indicator (h1.norm.const_mul C) measurableSet_closedBall
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x =>
      (memLp_bumpDerivAt j x p).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    ?_ hbound_int (Eventually.of_forall fun z => ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun z => ?_
    have hx' : heisDist x x₀ < 1 := hx
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs (bumpDerivAt _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (abs_bumpDerivAt_le hL j x p z) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz]
      have hz' : scale j / 8 + 1 < heisDist z x₀ := lt_of_not_ge fun h => hz (by
        rw [Metric.mem_closedBall, dist_eq_heisDist]
        exact h)
      have h2 := heisDist_triangle hk z x x₀
      rw [bumpDerivAt_eq_zero hk p (by linarith), zero_mul, norm_zero]
  · have h1 := (continuous_horizontalDeriv_bump p).comp (continuous_chart_left (scale j) z)
    exact (((h1.const_mul _).const_mul _).mul continuous_const).continuousAt

theorem continuous_synthesisDeriv (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Continuous fun x : Heis k => synthesisDeriv a x p := by
  unfold synthesisDeriv Finsupp.sum
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_integral_bumpDerivAt hk j p (a j))

theorem bumpDerivAt_add (j : ℤ) (x : Heis k) (p q : (Fin k → ℝ) × (Fin k → ℝ)) (z : Heis k) :
    bumpDerivAt j x (p + q) z = bumpDerivAt j x p z + bumpDerivAt j x q z := by
  simp only [bumpDerivAt, map_add]
  ring

theorem bumpDerivAt_smul (j : ℤ) (x : Heis k) (c : ℝ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (z : Heis k) : bumpDerivAt j x (c • p) z = c * bumpDerivAt j x p z := by
  simp only [bumpDerivAt, map_smul, smul_eq_mul]
  ring

theorem integrable_bumpDerivAt_mul (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    Integrable (fun z => bumpDerivAt j x p z * f z) volume :=
  (memLp_bumpDerivAt j x p).integrable_mul (Lp.memLp f)

theorem synthesisDeriv_add (a : Test k) (x : Heis k) (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    synthesisDeriv a x (p + q) = synthesisDeriv a x p + synthesisDeriv a x q := by
  unfold synthesisDeriv Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bumpDerivAt_add, add_mul]
  rw [integral_add (integrable_bumpDerivAt_mul j x p (a j))
    (integrable_bumpDerivAt_mul j x q (a j)), mul_add]

theorem synthesisDeriv_smul (a : Test k) (x : Heis k) (c : ℝ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    synthesisDeriv a x (c • p) = c * synthesisDeriv a x p := by
  unfold synthesisDeriv Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bumpDerivAt_smul, mul_assoc]
  rw [integral_const_mul]
  ring

def testGradient (a : Test k) (x : Heis k) : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := synthesisDeriv a x
      map_add' := synthesisDeriv_add a x
      map_smul' := fun c p => by
        rw [synthesisDeriv_smul]
        rfl }

theorem testGradient_apply (a : Test k) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    testGradient a x p = synthesisDeriv a x p := rfl

theorem testBall_iff (hk : 0 < k) (a : Test k) : a ∈ testBall k ↔
    ∃ M : ℝ, 0 ≤ M ∧ √(testNormSq a) + M ≤ 1 ∧
      ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)), ‖testGradient a g p‖ ≤ M * horizNorm p := by
  refine exists_congr fun M => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact synthesis_stepBound_iff hk a

end

end B0197
