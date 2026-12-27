module

public import B0142.HeatSemigroup.Kernel

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def heatSemigroup (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (x + √t * z) ∂gaussianReal 0 1

theorem heatSemigroup_zero (f : ℝ → ℝ) (x : ℝ) : heatSemigroup 0 f x = f x := by
  simp [heatSemigroup]

theorem heatSemigroup_one_zero (f : ℝ → ℝ) :
    heatSemigroup 1 f 0 = ∫ z, f z ∂gaussianReal 0 1 := by
  simp [heatSemigroup]

theorem map_gaussianReal_affine {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ x + √t * z) = gaussianReal x t.toNNReal := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√t)
  have : (fun z ↦ x + √t * z) = (fun y ↦ x + y) ∘ (fun z ↦ √t * z) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt ht, ht]

theorem continuous_heatKernel (t x : ℝ) : Continuous (fun y ↦ heatKernel t x y) := by
  unfold heatKernel
  fun_prop

theorem heatSemigroup_eq_integral {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f)
    (x : ℝ) : heatSemigroup t f x = ∫ y, heatKernel t x y * f y := by
  unfold heatSemigroup
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun z ↦ x + √t * z)
    (by fun_prop) (f := f) hf.aestronglyMeasurable
  rw [map_gaussianReal_affine ht.le] at h
  rw [← h, integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 ht).ne']
  congr 1
  ext y
  rw [smul_eq_mul, gaussianPDFReal_eq_heatKernel ht.le]

theorem integrable_comp_affine {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (t x : ℝ) : Integrable (fun z ↦ f (x + √t * z)) (gaussianReal 0 1) :=
  Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable M
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hb _)

theorem heatSemigroup_mem_Icc {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ}
    (hab : ∀ x, f x ∈ Icc a b) (t x : ℝ) : heatSemigroup t f x ∈ Icc a b := by
  have hb : ∀ x, |f x| ≤ |a| + |b| := fun x ↦ abs_le.2
    ⟨by linarith [(hab x).1, neg_abs_le a, abs_nonneg b],
      by linarith [(hab x).2, le_abs_self b, abs_nonneg a]⟩
  have hi := integrable_comp_affine hf hb t x
  unfold heatSemigroup
  constructor
  · have := integral_mono (integrable_const a) hi fun z ↦ (hab (x + √t * z)).1
    simpa using this
  · have := integral_mono hi (integrable_const b) fun z ↦ (hab (x + √t * z)).2
    simpa using this

theorem integrable_abs_gaussianReal : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact h.abs

theorem abs_heatSemigroup_sub_le {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (t s x x' : ℝ) :
    |heatSemigroup t f x - heatSemigroup s f x'| ≤
      L * |x - x'| + L * |√t - √s| * ∫ z, |z| ∂gaussianReal 0 1 := by
  have hm := hf.continuous.measurable
  unfold heatSemigroup
  rw [← integral_sub (integrable_comp_affine hm hb t x) (integrable_comp_affine hm hb s x')]
  have hg : Integrable (fun z : ℝ ↦ L * |x - x'| + L * |√t - √s| * |z|) (gaussianReal 0 1) :=
    (integrable_const _).add (integrable_abs_gaussianReal.const_mul _)
  have h := norm_integral_le_of_norm_le hg (ae_of_all _ fun z ↦ by
    rw [Real.norm_eq_abs]
    have h1 := hf.dist_le_mul (x + √t * z) (x' + √s * z)
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : |x + √t * z - (x' + √s * z)| ≤ |x - x'| + |√t - √s| * |z| := by
      have : x + √t * z - (x' + √s * z) = (x - x') + (√t - √s) * z := by ring
      rw [this, ← abs_mul]
      exact abs_add_le _ _
    calc |f (x + √t * z) - f (x' + √s * z)| ≤ L * |x + √t * z - (x' + √s * z)| := h1
      _ ≤ L * (|x - x'| + |√t - √s| * |z|) := by gcongr
      _ = L * |x - x'| + L * |√t - √s| * |z| := by ring)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (integrable_abs_gaussianReal.const_mul _),
    integral_const, integral_const_mul]
  simp

theorem lipschitzWith_heatSemigroup {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (t : ℝ) : LipschitzWith L (heatSemigroup t f) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have := abs_heatSemigroup_sub_le hf hb t t x x'
  simpa using this

theorem continuous_heatSemigroup {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) : Continuous (fun p : ℝ × ℝ ↦ heatSemigroup p.1 f p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  set c := ∫ z, |z| ∂gaussianReal 0 1
  have hg : Continuous (fun q : ℝ × ℝ ↦ L * |q.2 - p.2| + L * |√q.1 - √p.1| * c) := by
    fun_prop
  have hg0 : Tendsto (fun q : ℝ × ℝ ↦ L * |q.2 - p.2| + L * |√q.1 - √p.1| * c) (𝓝 p)
      (𝓝 0) := by
    have := hg.tendsto p
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hg0
  rw [Real.norm_eq_abs]
  exact abs_heatSemigroup_sub_le hf hb q.1 p.1 q.2 p.2

end B0142
