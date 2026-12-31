module

public import B0197.Embedding.Tests
public import B0197.Heis.Horizontal
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem horizontalDeriv_bump_apply (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizontalDeriv (bump k) g p = fderiv ℝ (bumpCoord k) (coordEquiv k g) (horizontalFrame g p) :=
  rfl

theorem differentiable_coordRep_bump : Differentiable ℝ (coordRep (bump k)) :=
  ((bumpCoord k).contDiff (n := 1)).differentiable one_ne_zero

theorem horizontalDeriv_bump_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
    ‖horizontalDeriv (bump k) g p‖ ≤ L * horizNorm p := by
  obtain ⟨L, hL0, hL⟩ := bump_step_le (k := k)
  exact ⟨L, hL0, (stepBound_iff_horizontalDeriv_bound differentiable_coordRep_bump).1 hL⟩

theorem heisDist_lt_of_norm_coord_le (hk : 0 < k) {g : Heis k}
    (hmem : ‖coordMeasurableEquiv k g‖ ≤ bumpRadius k) : heisDist 1 g < 1 / 8 := by
  have hv := horizNorm_le_of_norm_le hmem
  obtain ⟨-, -, ht⟩ := coord_abs_le_of_norm_le hmem
  have ht' : |g.t| ≤ bumpRadius k := ht
  have hsq : √(bumpRadius k) = 1 / (2 ^ 6 * ((k : ℝ) + 1)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq bumpRadius_pos.le (by positivity)]
    unfold bumpRadius
    field_simp
  have hs : √|g.t| ≤ 1 / 2 ^ 6 := by
    refine (Real.sqrt_le_sqrt ht').trans ?_
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) k
    nlinarith
  have hD := heisDist_one_le hk g
  have : horizNorm (hproj g) ≤ 1 / 2 ^ 11 := hv
  linarith

theorem horizontalDeriv_bump_eq_zero (hk : 0 < k) {g : Heis k} (hg : 1 / 8 ≤ heisDist 1 g) :
    horizontalDeriv (bump k) g = 0 := by
  have hns : coordEquiv k g ∉ tsupport (bumpCoord k) := by
    rw [(bumpCoord k).tsupport_eq, mem_closedBall_zero_iff]
    intro h
    have := heisDist_lt_of_norm_coord_le hk h
    linarith
  refine ContinuousLinearMap.ext fun p => ?_
  rw [horizontalDeriv_bump_apply, fderiv_of_notMem_tsupport ℝ hns]
  rfl

theorem continuous_symp_left (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Continuous fun g : Heis k => symp g.x g.y p.1 p.2 / 2 := by
  have hx := continuous_x (k := k)
  have hy := continuous_y (k := k)
  unfold symp
  fun_prop

theorem continuous_horizontalDeriv_bump (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Continuous fun g : Heis k => horizontalDeriv (bump k) g p := by
  have h1 : Continuous fun g : Heis k => fderiv ℝ (bumpCoord k) (coordEquiv k g) :=
    ((bumpCoord k).contDiff (n := 1)).continuous_fderiv one_ne_zero |>.comp continuous_coord
  have h2 : Continuous fun g : Heis k => horizontalFrame g p :=
    continuous_const.prodMk (continuous_symp_left p)
  exact h1.clm_apply h2

theorem memLp_horizontalDeriv_bump (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    MemLp (fun g : Heis k => horizontalDeriv (bump k) g p) 2 volume := by
  set F : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → ℝ :=
    fun e => fderiv ℝ (bumpCoord k) e (horizontalFrame ((coordEquiv k).symm e) p)
  have hF : Continuous F := by
    have h1 := ((bumpCoord k).contDiff (n := 1)).continuous_fderiv one_ne_zero
    have h2 : Continuous fun e => horizontalFrame ((coordEquiv k).symm e) p :=
      continuous_const.prodMk ((continuous_symp_left p).comp continuous_coord_symm)
    exact h1.clm_apply h2
  have hs : HasCompactSupport F := by
    refine ((bumpCoord k).hasCompactSupport.fderiv ℝ).mono' fun e he => subset_tsupport _ ?_
    intro h0
    apply he
    show fderiv ℝ (bumpCoord k) e _ = 0
    rw [h0]
    rfl
  exact (hF.memLp_of_hasCompactSupport hs).comp_measurePreserving measurePreserving_coord

def bumpDerivAt (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (z : Heis k) : ℝ :=
  (scale j)⁻¹ ^ (k + 1) * ((scale j)⁻¹ * horizontalDeriv (bump k) (chart (scale j) x z) p)

theorem memLp_bumpDerivAt (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    MemLp (bumpDerivAt j x p) 2 volume := by
  have h : MemLp (fun g : Heis k => horizontalDeriv (bump k) g p) 2
      (Measure.map (chart (scale j) x) volume) := by
    rw [map_chart (scale_pos j)]
    exact (memLp_horizontalDeriv_bump p).smul_measure ENNReal.ofReal_ne_top
  have h' := (memLp_map_measure_iff (continuous_horizontalDeriv_bump p).aestronglyMeasurable
    (measurable_chart _ x).aemeasurable).1 h
  exact (h'.const_mul _).const_mul _

theorem hasDerivAt_bumpAt (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (z : Heis k) :
    HasDerivAt (fun t : ℝ => bumpAt j (x * horiz (t • p)) z) (bumpDerivAt j x p z) 0 := by
  set r := scale j
  set y := chart r x z
  have h1 := hasDerivAt_comp_mul_horiz_zero (p := p) (differentiable_coordRep_bump (k := k)
    (coordEquiv k y))
  have h1' : HasDerivAt (fun u : ℝ => bump k (y * horiz (u • p)))
      (horizontalDeriv (bump k) y p) ((fun t : ℝ => r⁻¹ * t) 0) := by
    simpa using h1
  have h2 : HasDerivAt (fun t : ℝ => r⁻¹ * t) r⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r⁻¹
  have h3 := (HasDerivAt.scomp (0 : ℝ) h1' h2).const_mul (r⁻¹ ^ (k + 1))
  have e : (fun t : ℝ => bumpAt j (x * horiz (t • p)) z) =
      fun t => r⁻¹ ^ (k + 1) * ((fun u : ℝ => bump k (y * horiz (u • p))) ∘
        fun t : ℝ => r⁻¹ * t) t := by
    funext t
    simp only [bumpAt, Function.comp_apply, chart_mul, dilation_horiz, smul_smul, y, r]
  rw [e]
  exact h3

theorem inner_bumpL2_eq_integral (j : ℤ) (y : Heis k) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    inner ℝ (bumpL2 j y) f = ∫ z, bumpAt j y z * f z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_bumpAt j y).coeFn_toLp] with z hz
  rw [bumpL2, hz, Real.inner_apply]

theorem bumpDerivAt_eq_zero (hk : 0 < k) {j : ℤ} {x z : Heis k} (p : (Fin k → ℝ) × (Fin k → ℝ))
    (h : scale j / 8 ≤ heisDist z x) : bumpDerivAt j x p z = 0 := by
  have hr := scale_pos j
  have h1 : 1 / 8 ≤ heisDist 1 (chart (scale j) x z) := by
    rw [heisDist_one_chart hk hr, le_inv_mul_iff₀ hr]
    linarith
  simp [bumpDerivAt, horizontalDeriv_bump_eq_zero hk h1]

theorem hasDerivAt_inner_bumpL2 (hk : 0 < k) (j : ℤ) (x : Heis k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    HasDerivAt (fun t : ℝ => inner ℝ (bumpL2 j (x * horiz (t • p))) f)
      (∫ z, bumpDerivAt j x p z * f z) 0 := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨L, hL0, hL⟩ := horizontalDeriv_bump_le (k := k)
  have hr := scale_pos j
  set R := scale j / 8 + horizNorm p with hR
  set C := (scale j)⁻¹ ^ (k + 1) * ((scale j)⁻¹ * (L * horizNorm p)) with hCdef
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (inv_nonneg.2 hr.le) _)
    (mul_nonneg (inv_nonneg.2 hr.le) (mul_nonneg hL0 (horizNorm_nonneg p)))
  set S := Metric.closedBall x R
  have hSfin : volume S < ⊤ := measure_closedBall_lt_top
  have hbound_int : Integrable (S.indicator fun z => C * ‖f z‖) volume := by
    have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
    have h1 : Integrable (fun z => f z) (volume.restrict S) :=
      ((Lp.memLp f).restrict S).integrable one_le_two
    exact IntegrableOn.integrable_indicator (h1.norm.const_mul C) measurableSet_closedBall
  have hder : ∀ (z : Heis k) (t : ℝ), HasDerivAt (fun t : ℝ => bumpAt j (x * horiz (t • p)) z)
      (bumpDerivAt j (x * horiz (t • p)) p z) t :=
    fun z t => hasDerivAt_comp_mul_horiz_of_zero (f := fun g => bumpAt j g z)
      (D := fun g => bumpDerivAt j g p z) (fun g => hasDerivAt_bumpAt j g p z) t
  have hbd : ∀ (z : Heis k) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ‖bumpDerivAt j (x * horiz (t • p)) p z * f z‖ ≤ S.indicator (fun z => C * ‖f z‖) z := by
    intro z t ht
    have ht' : |t| < 1 := by simpa using ht
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs (bumpDerivAt _ _ _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [bumpDerivAt, abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hr) _),
        abs_of_pos (inv_pos.2 hr)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _).symm.le.trans (hL _ p)) (inv_nonneg.2 hr.le))
        (pow_nonneg (inv_nonneg.2 hr.le) _)
    · rw [Set.indicator_of_notMem hz]
      have hz' : R < heisDist z x := lt_of_not_ge fun h => hz (by
        rw [Metric.mem_closedBall, dist_eq_heisDist]
        exact h)
      have h1 : heisDist x (x * horiz (t • p)) ≤ horizNorm p := by
        refine (heisDist_mul_horiz_le x (t • p)).trans ?_
        rw [horizNorm_smul]
        have := horizNorm_nonneg p
        nlinarith [abs_nonneg t]
      have h2 := heisDist_triangle hk z (x * horiz (t • p)) x
      rw [heisDist_comm (x * horiz (t • p)) x] at h2
      rw [bumpDerivAt_eq_zero hk p (by linarith), zero_mul, norm_zero]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (z : Heis k) => bumpAt j (x * horiz (t • p)) z * f z)
    (F' := fun (t : ℝ) (z : Heis k) => bumpDerivAt j (x * horiz (t • p)) p z * f z)
    (x₀ := 0) (bound := S.indicator fun z => C * ‖f z‖) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t =>
      ((memLp_bumpAt j _).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable))
    ((memLp_bumpAt j _).integrable_mul (Lp.memLp f))
    ((memLp_bumpDerivAt j _ p).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Eventually.of_forall hbd) hbound_int
    (Eventually.of_forall fun z t _ => (hder z t).mul_const (f z))
  obtain ⟨-, hd⟩ := key
  simp only [zero_smul, horiz_zero, mul_one] at hd
  simp only [inner_bumpL2_eq_integral]
  exact hd

def synthesisDeriv (a : Test k) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ :=
  a.sum fun j f => scale j * ∫ z, bumpDerivAt j x p z * f z

theorem hasDerivAt_synthesis (hk : 0 < k) (a : Test k) (x : Heis k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    HasDerivAt (fun t : ℝ => synthesis a (x * horiz (t • p))) (synthesisDeriv a x p) 0 := by
  unfold synthesis synthesisDeriv Finsupp.sum
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_inner_bumpL2 hk j x p (a j)).const_mul (scale j)

theorem synthesis_stepBound_iff (hk : 0 < k) (a : Test k) {M : ℝ} :
    (∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
      ‖synthesis a (g * horiz p) - synthesis a g‖ ≤ M * horizNorm p) ↔
      ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
        ‖synthesisDeriv a g p‖ ≤ M * horizNorm p :=
  stepBound_iff_of_hasDerivAt (hasDerivAt_synthesis hk a)

end

end B0197
