module

public import B0197.Heis.Measure
public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace B0197

open Statements MeasureTheory Topology

noncomputable section

variable {k : ℕ}

theorem continuous_x : Continuous fun g : Heis k => g.x :=
  continuous_fst.comp (continuous_fst.comp continuous_coord)

theorem continuous_y : Continuous fun g : Heis k => g.y :=
  continuous_snd.comp (continuous_fst.comp continuous_coord)

theorem continuous_t : Continuous fun g : Heis k => g.t :=
  continuous_snd.comp continuous_coord

theorem continuous_mul_left_heis (g : Heis k) : Continuous fun u : Heis k => g * u := by
  refine continuous_of_coord ?_
  show Continuous fun u : Heis k => (((g.x + u.x, g.y + u.y),
    g.t + u.t + symp g.x g.y u.x u.y / 2) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  have hx := continuous_x (k := k)
  have hy := continuous_y (k := k)
  have ht := continuous_t (k := k)
  unfold symp
  fun_prop

theorem tendsto_heisDist_right (hk : 0 < k) (g : Heis k) :
    Filter.Tendsto (fun g' => heisDist g g') (𝓝 g) (𝓝 0) := by
  set B : Heis k → ℝ := fun g' => horizNorm (hproj (g⁻¹ * g')) + 4 * √|(g⁻¹ * g').t|
  have hB : Continuous B := by
    rw [continuous_iff_coord]
    show Continuous fun e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ =>
      √(∑ i, ((-g.x i + e.1.1 i) ^ 2 + (-g.y i + e.1.2 i) ^ 2)) +
        4 * √|-g.t + e.2 + symp (-g.x) (-g.y) e.1.1 e.1.2 / 2|
    unfold symp
    fun_prop
  have hB0 : B g = 0 := by
    simp only [B, inv_mul_cancel, hproj, Heis.one_x, Heis.one_y, Heis.one_t, abs_zero,
      Real.sqrt_zero, mul_zero, add_zero]
    exact horizNorm_zero
  have h := hB.tendsto g
  rw [hB0] at h
  refine squeeze_zero (fun g' => heisDist_nonneg g g') (fun g' => ?_) h
  rw [heisDist_eq_one_left]
  exact heisDist_one_le hk _

theorem nhds_basis_heisDist (hk : 0 < k) (g : Heis k) :
    (𝓝 g).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {g' | heisDist g' g < ε} := by
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨ε, hε, hsub⟩ => ?_⟩⟩
  · have hcont : Continuous fun e => g * (coordEquiv k).symm e :=
      (continuous_mul_left_heis g).comp continuous_coord_symm
    have hg0 : g * (coordEquiv k).symm 0 = g := mul_one g
    have h0 : (fun e => g * (coordEquiv k).symm e) ⁻¹' s ∈
        𝓝 (0 : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hs)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h0
    refine ⟨min (δ / 2) 1, by positivity, fun g' hg' => ?_⟩
    have hD : heisDist 1 (g⁻¹ * g') < min (δ / 2) 1 := by
      rw [← heisDist_eq_one_left, heisDist_comm]
      exact hg'
    have hD0 := heisDist_nonneg 1 (g⁻¹ * g')
    have hm1 : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
    have hm2 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have hn := norm_coord_le_of_heisDist_le hk hD.le
    have hlt : max (min (δ / 2) 1) (min (δ / 2) 1 ^ 2) < δ := by
      refine max_lt (by linarith) ?_
      nlinarith
    have hmem : coordEquiv k (g⁻¹ * g') ∈
        Metric.ball (0 : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) δ := by
      rw [mem_ball_zero_iff]
      exact hn.trans_lt hlt
    have := hball hmem
    simpa only [Set.mem_preimage, Equiv.symm_apply_apply, mul_inv_cancel_left] using this
  · refine Filter.mem_of_superset ?_ hsub
    filter_upwards [(tendsto_heisDist_right hk g).eventually (gt_mem_nhds hε)] with g' hg'
    rw [heisDist_comm]
    exact hg'

abbrev heisMetricSpace (hk : 0 < k) : MetricSpace (Heis k) where
  dist := heisDist
  dist_self := heisDist_self
  dist_comm := heisDist_comm
  dist_triangle := heisDist_triangle hk
  eq_of_dist_eq_zero := eq_of_heisDist_eq_zero hk

instance [h : Fact (0 < k)] : MetricSpace (Heis k) :=
  (heisMetricSpace h.out).replaceTopology (by
    refine TopologicalSpace.ext_nhds fun g => ?_
    exact (nhds_basis_heisDist h.out g).eq_of_same_basis
      (@Metric.nhds_basis_ball _ (heisMetricSpace h.out).toPseudoMetricSpace g))

theorem heisDist_one_chart (hk : 0 < k) {r : ℝ} (hr : 0 < r) (x z : Heis k) :
    heisDist 1 (chart r x z) = r⁻¹ * heisDist z x := by
  rw [chart, ← dilation_one r⁻¹, heisDist_dilation hk (inv_pos.2 hr), heisDist_eq_one_left z x]

section Instances

variable [Fact (0 < k)]

theorem dist_eq_heisDist (g h : Heis k) : dist g h = heisDist g h := rfl

theorem closedBall_eq_image (g : Heis k) (r : ℝ) :
    Metric.closedBall g r = (g * ·) '' Metric.closedBall 1 r := by
  ext g'
  simp only [Metric.mem_closedBall, dist_eq_heisDist, Set.mem_image]
  constructor
  · intro hg'
    refine ⟨g⁻¹ * g', ?_, mul_inv_cancel_left g g'⟩
    have := heisDist_mul_left g (g⁻¹ * g') 1
    rw [mul_inv_cancel_left, mul_one] at this
    rw [← this]
    exact hg'
  · rintro ⟨u, hu, rfl⟩
    have := heisDist_mul_left g u 1
    rw [mul_one] at this
    rw [this]
    exact hu

theorem isCompact_closedBall_one (r : ℝ) : IsCompact (Metric.closedBall (1 : Heis k) r) := by
  have hK : IsCompact (coordHomeomorph k ⁻¹' Metric.closedBall 0 (max r (r ^ 2))) :=
    (coordHomeomorph k).isCompact_preimage.2 (isCompact_closedBall _ _)
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun g hg => ?_
  rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm] at hg
  simp only [Set.mem_preimage, mem_closedBall_zero_iff]
  exact norm_coord_le_of_heisDist_le (Fact.out) hg

instance : ProperSpace (Heis k) :=
  ⟨fun g r => by
    rw [closedBall_eq_image]
    exact (isCompact_closedBall_one r).image (continuous_mul_left_heis g)⟩

theorem preimage_chart_closedBall {r : ℝ} (hr : 0 < r) (x : Heis k) (ρ : ℝ) :
    chart r x ⁻¹' Metric.closedBall 1 ρ = Metric.closedBall x (r * ρ) := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_heisDist]
  rw [heisDist_comm, heisDist_one_chart (Fact.out) hr, inv_mul_le_iff₀ hr]

theorem volume_closedBall_eq {r : ℝ} (hr : 0 < r) (x : Heis k) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ (2 * k + 2)) * volume (Metric.closedBall (1 : Heis k) 1) := by
  have h := preimage_chart_closedBall hr x 1
  rw [mul_one] at h
  rw [← h, ← Measure.map_apply (measurable_chart r x) Metric.isClosed_closedBall.measurableSet,
    map_chart hr]
  rfl

instance : IsUnifLocDoublingMeasure (volume : Measure (Heis k)) := by
  refine ⟨⟨(2 : NNReal) ^ (2 * k + 2), ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x
  rw [volume_closedBall_eq (by positivity) x, volume_closedBall_eq hε x, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.coe_pow]
  simp

instance : IsFiniteMeasureOnCompacts (volume : Measure (Heis k)) :=
  ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 1
    refine (measure_mono hr).trans_lt ?_
    have : Metric.closedBall (1 : Heis k) r = {g : Heis k | heisDist 1 g ≤ r} := by
      ext g
      simp only [Metric.mem_closedBall, dist_eq_heisDist, Set.mem_ofPred_eq, heisDist_comm]
    rw [this]
    exact volume_closedBall_lt_top (Fact.out) r⟩

end Instances

end

end B0197
