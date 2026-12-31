module

public import B0197.Heis.CoordinateLipschitz
public import B0197.Kernel.DerivativeKernel
public import B0197.Heis.Haar

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def auxiliaryProfile (g : Heis k) (w : CoordinateSpace k) : ℝ :=
  bump k g * rampProduct (coordVector g - w)

def auxiliaryMeasure (k : ℕ) : Measure (Heis k × CoordinateSpace k) :=
  (volume : Measure (Heis k)).prod
    (volume.restrict (Metric.closedBall (0 : CoordinateSpace k) 1))

theorem continuous_auxiliaryProfile :
    Continuous fun p : Heis k × CoordinateSpace k => auxiliaryProfile p.1 p.2 :=
  (continuous_bump.comp continuous_fst).mul (continuous_rampProduct.comp
    ((continuous_coordVector.comp continuous_fst).sub continuous_snd))

theorem abs_auxiliaryProfile_le (g : Heis k) (w : CoordinateSpace k) :
    |auxiliaryProfile g w| ≤ 2 ^ Fintype.card (CoordinateIndex k) := by
  rw [auxiliaryProfile, abs_mul]
  calc |bump k g| * |rampProduct (coordVector g - w)| ≤
        1 * 2 ^ Fintype.card (CoordinateIndex k) :=
        mul_le_mul (abs_bump_le_one g) (abs_rampProduct_le _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem bump_eq_zero_of_heisDist (hk : 0 < k) {g : Heis k} (hg : 1 / 8 ≤ heisDist 1 g) :
    bump k g = 0 := by
  by_contra h
  exact absurd (heisDist_lt_of_bump_ne_zero hk h) (not_lt.2 hg)

theorem auxiliaryProfile_eq_zero (hk : 0 < k) {g : Heis k} (hg : 1 / 8 ≤ heisDist 1 g)
    (w : CoordinateSpace k) : auxiliaryProfile g w = 0 := by
  rw [auxiliaryProfile, bump_eq_zero_of_heisDist hk hg, zero_mul]

theorem bumpRadius_lt_half : bumpRadius k < 1 / 2 := by
  unfold bumpRadius
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have := Nat.cast_nonneg (α := ℝ) k
    nlinarith
  nlinarith

theorem norm_coord_lt_of_bump_ne_zero {g : Heis k} (hg : bump k g ≠ 0) :
    ‖coordMeasurableEquiv k g‖ < bumpRadius k := by
  have hmem : coordMeasurableEquiv k g ∈ Metric.ball (0 : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
      (bumpRadius k) := by
    have : coordMeasurableEquiv k g ∈ Function.support (bumpCoord k) := hg
    rwa [(bumpCoord k).support_eq] at this
  rwa [mem_ball_zero_iff] at hmem

theorem exists_auxiliaryProfile_lipschitz (hk : 0 < k) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (w : CoordinateSpace k) (g g' : Heis k),
      |auxiliaryProfile g' w - auxiliaryProfile g w| ≤ L * heisDist g g' := by
  obtain ⟨Lf, hLf, hf⟩ := bump_lipschitz (k := k) hk
  set n := Fintype.card (CoordinateIndex k)
  refine ⟨Lf * 2 ^ n + 1 * (2 ^ n * (n : ℝ) * (1 + √(2 * k) * 1) + 2 * 2 ^ n), by positivity,
    fun w g g' => ?_⟩
  show |bump k g' * rampProduct (coordVector g' - w) - bump k g * rampProduct (coordVector g - w)|
    ≤ _
  refine abs_mul_sub_mul_le hk (h := fun g => rampProduct (coordVector g - w)) hLf
    (by positivity) zero_le_one hf abs_bump_le_one
    (fun g hg => (norm_coord_lt_of_bump_ne_zero hg).le.trans
      (bumpRadius_lt_half.le.trans (by norm_num))) (fun g g' => ?_)
    (fun g => abs_rampProduct_le _) g g'
  refine (abs_rampProduct_sub_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (norm_coordVector_sub_le g g') (by positivity)

theorem integrable_auxiliary (hk : 0 < k) {F : Heis k × CoordinateSpace k → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (hs : ∀ p : Heis k × CoordinateSpace k, 1 / 8 ≤ heisDist 1 p.1 → F p = 0) :
    Integrable F (auxiliaryMeasure k) := by
  have : Fact (0 < k) := ⟨hk⟩
  set S := Metric.closedBall (1 : Heis k) (1 / 8) ×ˢ (Set.univ : Set (CoordinateSpace k))
  have hS : MeasurableSet S := measurableSet_closedBall.prod MeasurableSet.univ
  have hSfin : auxiliaryMeasure k S ≠ ⊤ := by
    rw [auxiliaryMeasure, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  refine Integrable.mono' ((integrableOn_const hSfin).integrable_indicator hS)
    hF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
    exact hC p
  · have h1 : p.1 ∉ Metric.closedBall (1 : Heis k) (1 / 8) := fun h => hp ⟨h, Set.mem_univ _⟩
    rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at h1
    rw [Set.indicator_of_notMem hp, hs p h1.le, norm_zero]

theorem integrable_auxiliary_mul (hk : 0 < k) (u : Heis k) :
    Integrable (fun p : Heis k × CoordinateSpace k =>
      auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * u) p.2) (auxiliaryMeasure k) := by
  refine integrable_auxiliary hk (continuous_auxiliaryProfile.mul
    (continuous_auxiliaryProfile.comp ((continuous_mul_right_heis u).prodMap continuous_id)))
    (C := 2 ^ Fintype.card (CoordinateIndex k) * 2 ^ Fintype.card (CoordinateIndex k))
    (fun p => ?_) (fun p hp => by rw [auxiliaryProfile_eq_zero hk hp, zero_mul])
  rw [abs_mul]
  exact mul_le_mul (abs_auxiliaryProfile_le _ _) (abs_auxiliaryProfile_le _ _) (abs_nonneg _)
    (by positivity)

theorem integrable_abs_auxiliary (hk : 0 < k) :
    Integrable (fun p : Heis k × CoordinateSpace k => |auxiliaryProfile p.1 p.2|)
      (auxiliaryMeasure k) :=
  integrable_auxiliary hk (continuous_abs.comp continuous_auxiliaryProfile)
    (fun p => by rw [abs_abs]; exact abs_auxiliaryProfile_le _ _)
    (fun p hp => by rw [auxiliaryProfile_eq_zero hk hp, abs_zero])

def auxiliaryMass (k : ℕ) : ℝ := ∫ p, auxiliaryProfile p.1 p.2 ^ 2 ∂auxiliaryMeasure k

theorem auxiliaryMass_pos (hk : 0 < k) : 0 < auxiliaryMass k := by
  have : Fact (0 < k) := ⟨hk⟩
  have hint : Integrable (fun p : Heis k × CoordinateSpace k => auxiliaryProfile p.1 p.2 ^ 2)
      (auxiliaryMeasure k) := by
    refine (integrable_auxiliary_mul hk 1).congr (ae_of_all _ fun p => ?_)
    simp only [mul_one, sq]
  rw [auxiliaryMass, integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _) hint]
  set U := (coordMeasurableEquiv k) ⁻¹' Metric.ball 0 (bumpRadius k)
  set c₀ : CoordinateSpace k := fun _ => -3 / 4
  set V := Metric.ball c₀ (1 / 4)
  have hV : ∀ w ∈ V, ∀ i, |w i + 3 / 4| < 1 / 4 := fun w hw i => by
    have h := (dist_le_pi_dist w c₀ i).trans_lt hw
    rw [Real.dist_eq] at h
    have e : w i - c₀ i = w i + 3 / 4 := by
      simp only [c₀]
      ring
    rwa [e] at h
  have hsub : U ×ˢ V ⊆ Function.support
      (fun p : Heis k × CoordinateSpace k => auxiliaryProfile p.1 p.2 ^ 2) := by
    rintro ⟨g, w⟩ ⟨hg, hw⟩
    rw [Function.mem_support]
    refine pow_ne_zero 2 (mul_ne_zero ((bumpCoord k).pos_of_mem_ball hg).ne'
      (rampProduct_pos fun i => ?_).ne')
    have hg' : ‖coordMeasurableEquiv k g‖ < bumpRadius k := mem_ball_zero_iff.1 hg
    have h1 : |coordVector g i| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm (coordVector g) i).trans (norm_coordVector_le g)).trans_lt
        (hg'.trans bumpRadius_lt_half)
    have h2 := hV w hw i
    rw [Pi.sub_apply]
    linarith [(abs_lt.1 h1).1, (abs_lt.1 h2).2]
  have hVB : V ⊆ Metric.closedBall 0 1 := fun w hw => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have h2 := abs_lt.1 (hV w hw i)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [auxiliaryMeasure, Measure.prod_prod, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.2 hVB]
  have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure :=
    isAddHaarMeasure_horizontal
  have : (volume : Measure (((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have := isAddHaarMeasure_volume_pi (CoordinateIndex k)
  refine ENNReal.mul_pos ?_ (Metric.measure_ball_pos _ _ (by norm_num)).ne'
  rw [measurePreserving_coord.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact (Metric.measure_ball_pos _ _ bumpRadius_pos).ne'

def auxiliaryKernel (k : ℕ) (u : Heis k) : ℝ :=
  (auxiliaryMass k)⁻¹ *
    ∫ p, auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * u) p.2 ∂auxiliaryMeasure k

theorem auxiliaryKernel_one (hk : 0 < k) : auxiliaryKernel k 1 = 1 := by
  have h : (∫ p, auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * 1) p.2 ∂auxiliaryMeasure k) =
      auxiliaryMass k := by
    rw [auxiliaryMass]
    congr 1
    funext p
    rw [mul_one, sq]
  rw [auxiliaryKernel, h, inv_mul_cancel₀ (auxiliaryMass_pos hk).ne']

theorem auxiliaryKernel_eq_zero (hk : 0 < k) {u : Heis k} (hu : 1 / 4 ≤ heisDist 1 u) :
    auxiliaryKernel k u = 0 := by
  rw [auxiliaryKernel, integral_eq_zero_of_ae (ae_of_all _ fun p => ?_), mul_zero]
  show auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * u) p.2 = 0
  by_cases h1 : 1 / 8 ≤ heisDist 1 p.1
  · rw [auxiliaryProfile_eq_zero hk h1, zero_mul]
  by_cases h2 : 1 / 8 ≤ heisDist 1 (p.1 * u)
  · rw [auxiliaryProfile_eq_zero hk h2, mul_zero]
  exfalso
  have h3 : heisDist 1 u ≤ heisDist p.1 1 + heisDist 1 (p.1 * u) := by
    have := heisDist_triangle hk p.1 1 (p.1 * u)
    rwa [show heisDist p.1 (p.1 * u) = heisDist 1 u by
      rw [← heisDist_mul_left p.1 1 u, mul_one]] at this
  rw [heisDist_comm p.1 1] at h3
  linarith

theorem exists_auxiliaryKernel_lipschitz (hk : 0 < k) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ u u' : Heis k, |auxiliaryKernel k u' - auxiliaryKernel k u| ≤ A * heisDist u u' := by
  obtain ⟨L, hL0, hL⟩ := exists_auxiliaryProfile_lipschitz hk
  set N := ∫ p, |auxiliaryProfile p.1 p.2| ∂auxiliaryMeasure k
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  have hm := inv_pos.2 (auxiliaryMass_pos hk)
  refine ⟨(auxiliaryMass k)⁻¹ * (N * L), by positivity, fun u u' => ?_⟩
  rw [auxiliaryKernel, auxiliaryKernel, ← mul_sub, abs_mul, abs_of_pos hm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  rw [← integral_sub (integrable_auxiliary_mul hk u') (integrable_auxiliary_mul hk u)]
  calc |∫ p, (auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * u') p.2 -
        auxiliaryProfile p.1 p.2 * auxiliaryProfile (p.1 * u) p.2) ∂auxiliaryMeasure k| ≤
        ∫ p, |auxiliaryProfile p.1 p.2| * (L * heisDist u u') ∂auxiliaryMeasure k := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ => abs_nonneg _) ((integrable_abs_auxiliary hk).mul_const _)
          (ae_of_all _ fun p => ?_))
        dsimp only
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h := hL p.2 (p.1 * u) (p.1 * u')
        rwa [heisDist_mul_left] at h
    _ = N * L * heisDist u u' := by
        rw [integral_mul_const]
        ring

theorem integral_comp_chart_prod {r : ℝ} (hr : 0 < r) (x : Heis k)
    {F : Heis k × CoordinateSpace k → ℝ} (hF : AEStronglyMeasurable F (auxiliaryMeasure k)) :
    ∫ p, F (chart r x p.1, p.2) ∂auxiliaryMeasure k =
      r ^ (2 * k + 2) * ∫ p, F p ∂auxiliaryMeasure k := by
  have hmap : Measure.map (Prod.map (chart r x) id) (auxiliaryMeasure k) =
      ENNReal.ofReal (r ^ (2 * k + 2)) • auxiliaryMeasure k := by
    rw [auxiliaryMeasure, ← Measure.map_prod_map _ _ (measurable_chart r x) measurable_id,
      map_chart hr, Measure.map_id, Measure.prod_smul_left]
  have hF' : AEStronglyMeasurable F
      (Measure.map (Prod.map (chart r x) id) (auxiliaryMeasure k)) := by
    rw [hmap]
    exact hF.smul_measure _
  show ∫ p, F (Prod.map (chart r x) id p) ∂auxiliaryMeasure k = _
  rw [← integral_map ((measurable_chart r x).prodMap measurable_id).aemeasurable hF', hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end

end B0197
