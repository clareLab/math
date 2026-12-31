module

public import B0197.Heis.Dilation
public import B0197.Heis.Lattice
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace B0197

open Statements MeasureTheory Module

noncomputable section

variable {k : ℕ}

def coordEquiv (k : ℕ) : Heis k ≃ ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ where
  toFun g := ((g.x, g.y), g.t)
  invFun e := ⟨e.1.1, e.1.2, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace (Heis k) := TopologicalSpace.induced (coordEquiv k) inferInstance

theorem continuous_coord : Continuous (coordEquiv k) := continuous_induced_dom

theorem continuous_coord_symm : Continuous (coordEquiv k).symm :=
  continuous_induced_rng.2 (continuous_id.congr fun _ => rfl)

def coordHomeomorph (k : ℕ) : Heis k ≃ₜ ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ where
  toEquiv := coordEquiv k
  continuous_toFun := continuous_coord
  continuous_invFun := continuous_coord_symm

theorem continuous_of_coord {X : Type*} [TopologicalSpace X] {f : X → Heis k}
    (hf : Continuous fun a => coordEquiv k (f a)) : Continuous f :=
  continuous_induced_rng.2 hf

theorem continuous_iff_coord {f : Heis k → ℝ} :
    Continuous f ↔ Continuous fun e => f ((coordEquiv k).symm e) := by
  constructor
  · intro hf
    exact hf.comp continuous_coord_symm
  · intro hf
    have : f = (fun e => f ((coordEquiv k).symm e)) ∘ coordEquiv k := by
      funext g
      rfl
    rw [this]
    exact hf.comp continuous_coord

instance : TopologicalSpace.SeparableSpace (Heis k) :=
  (coordHomeomorph k).symm.surjective.denseRange.separableSpace
    (coordHomeomorph k).symm.continuous

instance : MeasurableSpace (Heis k) := borel (Heis k)

instance : BorelSpace (Heis k) := ⟨rfl⟩

def coordMeasurableEquiv (k : ℕ) : Heis k ≃ᵐ ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ :=
  (coordHomeomorph k).toMeasurableEquiv

theorem coordMeasurableEquiv_apply (g : Heis k) :
    coordMeasurableEquiv k g = ((g.x, g.y), g.t) := rfl

theorem coordMeasurableEquiv_symm_apply (e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) :
    (coordMeasurableEquiv k).symm e = ⟨e.1.1, e.1.2, e.2⟩ := rfl

instance : MeasureSpace (Heis k) := ⟨Measure.map (coordMeasurableEquiv k).symm volume⟩

theorem volume_heis_eq :
    (volume : Measure (Heis k)) = Measure.map (coordMeasurableEquiv k).symm volume := rfl

theorem measurePreserving_coord :
    MeasurePreserving (coordMeasurableEquiv k) volume volume :=
  ⟨(coordMeasurableEquiv k).measurable, MeasurableEquiv.map_map_symm _⟩

theorem map_affine_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {a : ℝ} (ha : a ≠ 0) (c : E) :
    Measure.map (fun v => a • (c - v)) μ = ENNReal.ofReal |(a ^ finrank ℝ E)⁻¹| • μ := by
  have e : (fun v : E => a • (c - v)) = (fun w => w + a • c) ∘ fun v => (-a) • v := by
    funext v
    simp only [Function.comp_apply, smul_sub, neg_smul]
    abel
  have hna : -a ≠ 0 := neg_ne_zero.2 ha
  rw [e, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul μ hna, Measure.map_smul, map_add_right_eq_self, neg_pow, mul_inv,
    abs_mul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_mul]
  fun_prop

theorem finrank_horizontal : finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) = k + k := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

def chart (r : ℝ) (x z : Heis k) : Heis k := dilation r⁻¹ (z⁻¹ * x)

def chartCoord (r : ℝ) (x : Heis k) (e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) :
    ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ :=
  (r⁻¹ • ((x.x, x.y) - e.1),
    (r⁻¹ ^ 2) • ((x.t - symp e.1.1 e.1.2 x.x x.y / 2) - e.2))

theorem chart_eq (r : ℝ) (x : Heis k) :
    chart r x = (coordMeasurableEquiv k).symm ∘ chartCoord r x ∘ coordMeasurableEquiv k := by
  funext z
  simp only [Function.comp_apply, coordMeasurableEquiv_symm_apply, coordMeasurableEquiv_apply,
    chartCoord, chart, dilation]
  ext i
  · simp [Heis.mul_x, Heis.inv_x, sub_eq_neg_add]
    ring
  · simp [Heis.mul_y, Heis.inv_y, sub_eq_neg_add]
    ring
  · simp only [Heis.mul_t, Heis.inv_t, Heis.inv_x, Heis.inv_y, symp_neg_left, smul_eq_mul]
    ring

theorem measurable_chartCoord (r : ℝ) (x : Heis k) : Measurable (chartCoord r x) := by
  have : Continuous (chartCoord r x) := by
    unfold chartCoord symp
    fun_prop
  exact this.measurable

theorem measurable_chart (r : ℝ) (x : Heis k) : Measurable (chart r x) := by
  rw [chart_eq]
  exact (coordMeasurableEquiv k).symm.measurable.comp
    ((measurable_chartCoord r x).comp (coordMeasurableEquiv k).measurable)

theorem map_chartCoord {r : ℝ} (hr : 0 < r) (x : Heis k) :
    Measure.map (chartCoord r x) volume = ENNReal.ofReal (r ^ (2 * k + 2)) • volume := by
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
    have := isAddHaarMeasure_volume_pi (Fin k)
    exact Measure.prod.instIsAddHaarMeasure _ _
  have h1 : MeasurePreserving (fun v : (Fin k → ℝ) × (Fin k → ℝ) => r⁻¹ • ((x.x, x.y) - v))
      volume (ENNReal.ofReal (r ^ (k + k)) • volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [map_affine_reflection _ hr', finrank_horizontal, inv_pow, inv_inv,
      abs_of_pos (by positivity)]
  have h2 : ∀ v : (Fin k → ℝ) × (Fin k → ℝ),
      Measure.map (fun t : ℝ => (r⁻¹ ^ 2) • ((x.t - symp v.1 v.2 x.x x.y / 2) - t)) volume =
        ENNReal.ofReal (r ^ 2) • volume := by
    intro v
    rw [map_affine_reflection _ (pow_ne_zero 2 hr'), Module.finrank_self, pow_one, inv_pow,
      inv_inv, abs_of_pos (by positivity)]
  have hm : Measurable (Function.uncurry fun (v : (Fin k → ℝ) × (Fin k → ℝ)) (t : ℝ) =>
      (r⁻¹ ^ 2) • ((x.t - symp v.1 v.2 x.x x.y / 2) - t)) := by
    have : Continuous (Function.uncurry fun (v : (Fin k → ℝ) × (Fin k → ℝ)) (t : ℝ) =>
        (r⁻¹ ^ 2) • ((x.t - symp v.1 v.2 x.x x.y / 2) - t)) := by
      unfold symp Function.uncurry
      fun_prop
    exact this.measurable
  have h3 := h1.skew_product hm (Filter.Eventually.of_forall h2)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul
    (by positivity), ← pow_add, show k + k + 2 = 2 * k + 2 by ring] at h3
  exact h3.map_eq

theorem map_chart {r : ℝ} (hr : 0 < r) (x : Heis k) :
    Measure.map (chart r x) volume = ENNReal.ofReal (r ^ (2 * k + 2)) • volume := by
  rw [chart_eq, ← Measure.map_map (coordMeasurableEquiv k).symm.measurable
    ((measurable_chartCoord r x).comp (coordMeasurableEquiv k).measurable),
    ← Measure.map_map (measurable_chartCoord r x) (coordMeasurableEquiv k).measurable,
    measurePreserving_coord.map_eq, map_chartCoord hr, Measure.map_smul, ← volume_heis_eq]
  exact (coordMeasurableEquiv k).symm.measurable.aemeasurable

theorem integral_comp_chart {r : ℝ} (hr : 0 < r) (x : Heis k) {F : Heis k → ℝ}
    (hF : AEStronglyMeasurable F volume) :
    ∫ z, F (chart r x z) = r ^ (2 * k + 2) * ∫ w, F w := by
  have hF' : AEStronglyMeasurable F (Measure.map (chart r x) volume) := by
    rw [map_chart hr]
    exact hF.smul_measure _
  rw [← integral_map (measurable_chart r x).aemeasurable hF', map_chart hr,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem norm_coord_le_of_heisDist_le (hk : 0 < k) {R : ℝ} {g : Heis k}
    (hg : heisDist 1 g ≤ R) : ‖coordMeasurableEquiv k g‖ ≤ max R (R ^ 2) := by
  have hR : 0 ≤ R := (heisDist_nonneg 1 g).trans hg
  have hD := heisDist_nonneg 1 g
  have h4 := four_abs_t_le_heisDist_sq hk g
  rw [coordMeasurableEquiv_apply, Prod.norm_def, Prod.norm_def]
  refine max_le (max_le ?_ ?_) ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact ((abs_le_horizNorm_left g i).trans ((horizNorm_le_heisDist hk g).trans hg)).trans
      (le_max_left _ _)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact ((abs_le_horizNorm_right g i).trans ((horizNorm_le_heisDist hk g).trans hg)).trans
      (le_max_left _ _)
  · rw [Real.norm_eq_abs]
    have : heisDist 1 g ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hD hg 2
    exact le_max_of_le_right (by nlinarith [abs_nonneg g.t])

theorem volume_closedBall_lt_top (hk : 0 < k) (R : ℝ) :
    volume {g : Heis k | heisDist 1 g ≤ R} < ⊤ := by
  have hsub : {g : Heis k | heisDist 1 g ≤ R} ⊆
      coordMeasurableEquiv k ⁻¹' Metric.closedBall 0 (max R (R ^ 2)) := fun g hg => by
    simp only [Set.mem_preimage, mem_closedBall_zero_iff]
    exact norm_coord_le_of_heisDist_le hk hg
  refine (measure_mono hsub).trans_lt ?_
  rw [measurePreserving_coord.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  exact measure_closedBall_lt_top

end

end B0197
