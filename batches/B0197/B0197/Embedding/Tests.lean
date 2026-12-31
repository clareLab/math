module

public import B0197.Embedding.Bump
public import B0197.Heis.MetricSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def scale (j : ℤ) : ℝ := (2 : ℝ) ^ (-j)

theorem scale_pos (j : ℤ) : 0 < scale j := zpow_pos two_pos _

def bumpAt (j : ℤ) (x z : Heis k) : ℝ := (scale j)⁻¹ ^ (k + 1) * bump k (chart (scale j) x z)

theorem aestronglyMeasurable_bump : AEStronglyMeasurable (bump k) volume :=
  continuous_bump.aestronglyMeasurable

theorem memLp_bump_comp_chart (j : ℤ) (x : Heis k) :
    MemLp (fun z => bump k (chart (scale j) x z)) 2 volume := by
  have h : MemLp (bump k) 2 (Measure.map (chart (scale j) x) volume) := by
    rw [map_chart (scale_pos j)]
    exact memLp_bump.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff (continuous_bump.aestronglyMeasurable)
    (measurable_chart _ x).aemeasurable).1 h

theorem memLp_bumpAt (j : ℤ) (x : Heis k) : MemLp (bumpAt j x) 2 volume :=
  (memLp_bump_comp_chart j x).const_mul _

def bumpL2 (j : ℤ) (x : Heis k) : Lp ℝ 2 (volume : Measure (Heis k)) :=
  (memLp_bumpAt j x).toLp _

theorem inner_toLp {f g : Heis k → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, f z * g z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2, Real.inner_apply]

theorem norm_toLp_sq {f : Heis k → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  simp only [sq]

theorem integral_bumpAt_sq (j : ℤ) (x : Heis k) :
    ∫ z, bumpAt j x z ^ 2 = ∫ g, bump k g ^ 2 := by
  have hr := scale_pos j
  have e : (fun z => bumpAt j x z ^ 2) =
      fun z => (scale j)⁻¹ ^ (2 * k + 2) * (fun w => bump k w ^ 2) (chart (scale j) x z) := by
    funext z
    simp only [bumpAt]
    ring
  rw [e, integral_const_mul, integral_comp_chart hr x (F := fun w => bump k w ^ 2)
    ((continuous_bump.pow 2).aestronglyMeasurable), ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hr.ne', one_pow, one_mul]

def bumpNorm (k : ℕ) : ℝ := √(∫ g, bump k g ^ 2)

theorem bumpNorm_pos : 0 < bumpNorm k := Real.sqrt_pos.2 integral_bump_sq_pos

theorem norm_bumpL2 (j : ℤ) (x : Heis k) : ‖bumpL2 j x‖ = bumpNorm k := by
  rw [bumpNorm, ← integral_bumpAt_sq j x, ← norm_toLp_sq (memLp_bumpAt j x),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem bumpAt_mul_eq_zero (hk : 0 < k) {j : ℤ} {x y : Heis k}
    (hxy : scale j ≤ heisDist x y) (z : Heis k) : bumpAt j y z * bumpAt j x z = 0 := by
  have hr := scale_pos j
  by_contra hne
  have hy : bump k (chart (scale j) y z) ≠ 0 := fun h => hne (by simp [bumpAt, h])
  have hx : bump k (chart (scale j) x z) ≠ 0 := fun h => hne (by simp [bumpAt, h])
  have h1 := heisDist_lt_of_bump_ne_zero hk hx
  have h2 := heisDist_lt_of_bump_ne_zero hk hy
  rw [heisDist_one_chart hk hr] at h1 h2
  have h1' : heisDist z x < scale j / 8 := by
    rw [inv_mul_lt_iff₀ hr] at h1
    linarith
  have h2' : heisDist z y < scale j / 8 := by
    rw [inv_mul_lt_iff₀ hr] at h2
    linarith
  have := heisDist_triangle hk x z y
  rw [heisDist_comm x z] at this
  linarith

theorem inner_bumpL2_eq_zero (hk : 0 < k) {j : ℤ} {x y : Heis k}
    (hxy : scale j ≤ heisDist x y) : inner ℝ (bumpL2 j y) (bumpL2 j x) = 0 := by
  rw [bumpL2, bumpL2, inner_toLp]
  simp only [bumpAt_mul_eq_zero hk hxy, integral_zero]

def bumpSupportBox (k : ℕ) : Set (Heis k) :=
  coordMeasurableEquiv k ⁻¹' Metric.closedBall 0 (max (9 / 8) ((9 / 8) ^ 2))

theorem measurableSet_bumpSupportBox : MeasurableSet (bumpSupportBox k) :=
  (coordMeasurableEquiv k).measurable measurableSet_closedBall

theorem volume_bumpSupportBox_lt_top : volume (bumpSupportBox k) < ⊤ := by
  rw [bumpSupportBox,
    measurePreserving_coord.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  exact measure_closedBall_lt_top

theorem integral_bump_sub_sq_le (hk : 0 < k) {L : ℝ}
    (hL : ∀ g g' : Heis k, |bump k g' - bump k g| ≤ L * heisDist g g') {u : Heis k}
    (hu : heisDist 1 u ≤ 1) :
    ∫ w, (bump k (w * u) - bump k w) ^ 2 ≤
      (L * heisDist 1 u) ^ 2 * volume.real (bumpSupportBox k) := by
  have hpt : ∀ w, (bump k (w * u) - bump k w) ^ 2 ≤
      (bumpSupportBox k).indicator (fun _ => (L * heisDist 1 u) ^ 2) w := by
    intro w
    by_cases hz : bump k (w * u) - bump k w = 0
    · rw [hz]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) w
    have hw : w ∈ bumpSupportBox k := by
      have hD : heisDist 1 w ≤ 9 / 8 := by
        by_cases h0 : bump k w = 0
        · have h1 : bump k (w * u) ≠ 0 := by
            intro h1
            exact hz (by rw [h0, h1, sub_zero])
          have h2 := heisDist_lt_of_bump_ne_zero hk h1
          have h3 := heisDist_triangle hk 1 (w * u) w
          have h5 : heisDist (w * u) w = heisDist u 1 := by
            rw [← heisDist_mul_left w u 1, mul_one]
          linarith [heisDist_comm u 1]
        · have := heisDist_lt_of_bump_ne_zero hk h0
          linarith
      simp only [bumpSupportBox, Set.mem_preimage, mem_closedBall_zero_iff]
      exact norm_coord_le_of_heisDist_le hk hD
    rw [Set.indicator_of_mem hw]
    have h1 := hL w (w * u)
    have h2 : heisDist w (w * u) = heisDist 1 u := by
      rw [← heisDist_mul_left w 1 u, mul_one]
    rw [h2] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hint : Integrable ((bumpSupportBox k).indicator fun _ => (L * heisDist 1 u) ^ 2) volume :=
    (integrableOn_const volume_bumpSupportBox_lt_top.ne).integrable_indicator
      measurableSet_bumpSupportBox
  calc ∫ w, (bump k (w * u) - bump k w) ^ 2 ≤
        ∫ w, (bumpSupportBox k).indicator (fun _ => (L * heisDist 1 u) ^ 2) w :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = (L * heisDist 1 u) ^ 2 * volume.real (bumpSupportBox k) := by
        rw [integral_indicator_const _ measurableSet_bumpSupportBox, smul_eq_mul, mul_comm]

theorem chart_mul (r : ℝ) (x h z : Heis k) :
    chart r (x * h) z = chart r x z * dilation r⁻¹ h := by
  rw [chart, chart, ← dilation_mul, mul_assoc]

theorem norm_bumpL2_sub_sq (j : ℤ) (x h : Heis k) :
    ‖bumpL2 j (x * h) - bumpL2 j x‖ ^ 2 =
      ∫ w, (bump k (w * dilation (scale j)⁻¹ h) - bump k w) ^ 2 := by
  have hr := scale_pos j
  rw [bumpL2, bumpL2, ← MemLp.toLp_sub, norm_toLp_sq]
  have e : (fun z => ((bumpAt j (x * h)) - bumpAt j x) z ^ 2) =
      fun z => (scale j)⁻¹ ^ (2 * k + 2) *
        (fun w => (bump k (w * dilation (scale j)⁻¹ h) - bump k w) ^ 2) (chart (scale j) x z) := by
    funext z
    simp only [Pi.sub_apply, bumpAt, chart_mul]
    ring
  have hm : AEStronglyMeasurable
      (fun w => (bump k (w * dilation (scale j)⁻¹ h) - bump k w) ^ 2) volume := by
    have hc : Continuous fun w : Heis k => w * dilation (scale j)⁻¹ h := by
      refine continuous_of_coord ?_
      show Continuous fun w : Heis k => (((w.x + (dilation (scale j)⁻¹ h).x,
        w.y + (dilation (scale j)⁻¹ h).y), w.t + (dilation (scale j)⁻¹ h).t +
          symp w.x w.y (dilation (scale j)⁻¹ h).x (dilation (scale j)⁻¹ h).y / 2) :
            ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
      have hx : Continuous fun w : Heis k => w.x := continuous_fst.comp
        (continuous_fst.comp continuous_coord)
      have hy : Continuous fun w : Heis k => w.y := continuous_snd.comp
        (continuous_fst.comp continuous_coord)
      have ht : Continuous fun w : Heis k => w.t := continuous_snd.comp continuous_coord
      unfold symp
      fun_prop
    exact (((continuous_bump.comp hc).sub continuous_bump).pow 2).aestronglyMeasurable
  rw [e, integral_const_mul, integral_comp_chart hr x hm, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hr.ne', one_pow, one_mul]

theorem norm_bumpL2_sub_le (hk : 0 < k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℤ) (x h : Heis k),
    ‖bumpL2 j (x * h) - bumpL2 j x‖ ≤ K * ((scale j)⁻¹ * heisDist 1 h) := by
  obtain ⟨L, hL0, hL⟩ := bump_lipschitz hk
  set V := volume.real (bumpSupportBox k)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨max (L * √V) (2 * bumpNorm k), le_max_of_le_right (by
    have := (bumpNorm_pos (k := k)).le; positivity), fun j x h => ?_⟩
  have hr := scale_pos j
  set d := (scale j)⁻¹ * heisDist 1 h
  have hd : heisDist 1 (dilation (scale j)⁻¹ h) = d := by
    rw [← dilation_one (scale j)⁻¹, heisDist_dilation hk (inv_pos.2 hr)]
  have hd0 : 0 ≤ d := hd ▸ heisDist_nonneg _ _
  rcases le_or_gt d 1 with hd1 | hd1
  · have h1 := integral_bump_sub_sq_le hk hL (hd.symm ▸ hd1 : heisDist 1 _ ≤ 1)
    rw [hd, ← norm_bumpL2_sub_sq] at h1
    have h2 : ‖bumpL2 j (x * h) - bumpL2 j x‖ ≤ L * d * √V := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hL0 hd0),
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    calc ‖bumpL2 j (x * h) - bumpL2 j x‖ ≤ L * d * √V := h2
      _ = (L * √V) * d := by ring
      _ ≤ max (L * √V) (2 * bumpNorm k) * d :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
  · calc ‖bumpL2 j (x * h) - bumpL2 j x‖ ≤ ‖bumpL2 j (x * h)‖ + ‖bumpL2 j x‖ := norm_sub_le _ _
      _ = 2 * bumpNorm k := by rw [norm_bumpL2, norm_bumpL2]; ring
      _ ≤ 2 * bumpNorm k * d := le_mul_of_one_le_right (by
          have := (bumpNorm_pos (k := k)).le; positivity) hd1.le
      _ ≤ max (L * √V) (2 * bumpNorm k) * d :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hd0

abbrev Test (k : ℕ) := ℤ →₀ Lp ℝ 2 (volume : Measure (Heis k))

def testNormSq (a : Test k) : ℝ := a.sum fun _ f => ‖f‖ ^ 2

def synthesis (a : Test k) (x : Heis k) : ℝ := a.sum fun j f => scale j * inner ℝ (bumpL2 j x) f

def testBall (k : ℕ) : Set (Test k) :=
  {a | ∃ M : ℝ, 0 ≤ M ∧ √(testNormSq a) + M ≤ 1 ∧
    ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
      ‖synthesis a (g * horiz p) - synthesis a g‖ ≤ M * horizNorm p}

theorem testNormSq_single (j : ℤ) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    testNormSq (Finsupp.single j f) = ‖f‖ ^ 2 := by
  rw [testNormSq, Finsupp.sum_single_index]
  simp

theorem synthesis_single (j : ℤ) (f : Lp ℝ 2 (volume : Measure (Heis k))) (x : Heis k) :
    synthesis (Finsupp.single j f) x = scale j * inner ℝ (bumpL2 j x) f := by
  rw [synthesis, Finsupp.sum_single_index]
  simp

end

end B0197
