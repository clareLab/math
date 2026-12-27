module

public import B0142.Ehrhard.OneDim
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem ehrhard_functional_one_dim {θ K : ℝ} {L : NNReal} (hθ : θ ∈ Ioo 0 1) {u v w : ℝ → ℝ}
    (hu : ∀ x, |u x| ≤ K) (hv : ∀ x, |v x| ≤ K) (hw : ∀ x, |w x| ≤ K)
    (hul : LipschitzWith L u) (hvl : LipschitzWith L v) (hwl : LipschitzWith L w)
    (h : ∀ x y, θ * u x + (1 - θ) * v y ≤ w (θ * x + (1 - θ) * y)) :
    θ * normalQuantile (∫ z, normalCDF (u z) ∂gaussianReal 0 1) +
      (1 - θ) * normalQuantile (∫ z, normalCDF (v z) ∂gaussianReal 0 1) ≤
      normalQuantile (∫ z, normalCDF (w z) ∂gaussianReal 0 1) := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hu 0)
  let F : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f t x ↦
    normalQuantile (heatSemigroup t (fun x ↦ normalCDF (f x)) x)
  let F₁ : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f t x ↦
    (normalPDF (F f t x))⁻¹ * deriv (heatSemigroup t (fun x ↦ normalCDF (f x))) x
  let F₂ : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f t x ↦
    (normalPDF (F f t x))⁻¹ * deriv (deriv (heatSemigroup t (fun x ↦ normalCDF (f x)))) x +
      F f t x * F₁ f t x ^ 2
  have htime : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ K) → LipschitzWith L f → ∀ t, 0 < t → ∀ x,
      HasDerivAt (fun s ↦ F f s x) ((F₂ f t x - F f t x * F₁ f t x ^ 2) / 2) t := by
    intro f hf hfl t ht x
    refine (hasDerivAt_normalQuantile_heatSemigroup_time hf hfl ht x).congr_deriv ?_
    simp only [F₂]
    ring
  have key := ehrhard_maximum_principle hθ hK (L := (normalPDF K)⁻¹ * (normalPDF 0 * L))
    (F u) (F v) (F w) (F₁ u) (F₁ v) (F₁ w) (F₂ u) (F₂ v) (F₂ w)
    (continuous_normalQuantile_heatSemigroup hu hul)
    (continuous_normalQuantile_heatSemigroup hv hvl)
    (continuous_normalQuantile_heatSemigroup hw hwl)
    (abs_normalQuantile_heatSemigroup_le hu hul) (abs_normalQuantile_heatSemigroup_le hv hvl)
    (abs_normalQuantile_heatSemigroup_le hw hwl)
    (abs_deriv_normalQuantile_heatSemigroup_le hw hwl)
    (fun t ht x ↦ hasDerivAt_normalQuantile_heatSemigroup hu hul ht x)
    (fun t ht x ↦ hasDerivAt_normalQuantile_heatSemigroup hv hvl ht x)
    (fun t ht x ↦ hasDerivAt_normalQuantile_heatSemigroup hw hwl ht x)
    (fun t ht x ↦ hasDerivAt_deriv_normalQuantile_heatSemigroup hu hul ht x)
    (fun t ht x ↦ hasDerivAt_deriv_normalQuantile_heatSemigroup hv hvl ht x)
    (fun t ht x ↦ hasDerivAt_deriv_normalQuantile_heatSemigroup hw hwl ht x)
    (htime u hu hul) (htime v hv hvl) (htime w hw hwl)
    (fun x y ↦ by
      simp only [F, normalQuantile_heatSemigroup_zero]
      exact h x y)
  simpa only [F, heatSemigroup_one_zero] using key

theorem integral_normalCDF_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    ∫ x, normalCDF (f x) ∂μ ∈ Icc (normalCDF (-K)) (normalCDF K) := by
  have hi : Integrable (fun x ↦ normalCDF (f x)) μ :=
    Integrable.of_bound (continuous_normalCDF.measurable.comp hf).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_normalCDF_le_one _)
  constructor
  · have := integral_mono (integrable_const (normalCDF (-K))) hi fun x ↦
      (normalCDF_mem_Icc_of_abs_le (hK x)).1
    simpa using this
  · have := integral_mono hi (integrable_const (normalCDF K)) fun x ↦
      (normalCDF_mem_Icc_of_abs_le (hK x)).2
    simpa using this

theorem integral_pi_succ (n : ℕ) {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun _ ↦ gaussianReal 0 1)) :
    ∫ x, g x ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ x, ∫ s, g (Fin.cons s x) ∂gaussianReal 0 1 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
  have hint := (hmp.integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurableEmbedding).2 hg
  rw [← hmp.integral_comp' g,
    integral_prod_symm (fun p ↦ g ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p)) hint]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero']

theorem dist_cons_cons_left {n : ℕ} (s : ℝ) (x y : Fin n → ℝ) :
    dist (Fin.cons s x : Fin (n + 1) → ℝ) (Fin.cons s y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simpa using dist_le_pi_dist x y i

theorem dist_cons_cons_right {n : ℕ} (s s' : ℝ) (x : Fin n → ℝ) :
    dist (Fin.cons s x : Fin (n + 1) → ℝ) (Fin.cons s' x) ≤ dist s s' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp

theorem cons_add_smul {n : ℕ} (θ μ s s' : ℝ) (x y : Fin n → ℝ) :
    θ • (Fin.cons s x : Fin (n + 1) → ℝ) + μ • Fin.cons s' y =
      Fin.cons (θ * s + μ * s') (θ • x + μ • y) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp

theorem ehrhard_functional_pi (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : ∀ (K : ℝ) (L : NNReal)
    (u v w : (Fin n → ℝ) → ℝ), (∀ x, |u x| ≤ K) → (∀ x, |v x| ≤ K) → (∀ x, |w x| ≤ K) →
    LipschitzWith L u → LipschitzWith L v → LipschitzWith L w →
    (∀ x y, θ * u x + (1 - θ) * v y ≤ w (θ • x + (1 - θ) • y)) →
    θ * normalQuantile (∫ x, normalCDF (u x) ∂Measure.pi fun _ ↦ gaussianReal 0 1) +
      (1 - θ) * normalQuantile (∫ x, normalCDF (v x) ∂Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      normalQuantile (∫ x, normalCDF (w x) ∂Measure.pi fun _ ↦ gaussianReal 0 1) := by
  induction n with
  | zero =>
    intro K L u v w _ _ _ _ _ _ h
    have hpi : (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) = Measure.dirac isEmptyElim :=
      Measure.pi_of_empty _
    rw [hpi, integral_dirac, integral_dirac, integral_dirac, normalQuantile_normalCDF,
      normalQuantile_normalCDF, normalQuantile_normalCDF]
    have := h isEmptyElim isEmptyElim
    rwa [Subsingleton.elim (θ • (isEmptyElim : Fin 0 → ℝ) + (1 - θ) • isEmptyElim)
      isEmptyElim] at this
  | succ n ih =>
    intro K L u v w hu hv hw hul hvl hwl h
    have hK : 0 ≤ K := le_trans (abs_nonneg _) (hu 0)
    let L' : NNReal := ⟨(normalPDF K)⁻¹ * (normalPDF 0 * L), by
      have := normalPDF_pos K
      have := normalPDF_pos 0
      positivity⟩
    let T : ((Fin (n + 1) → ℝ) → ℝ) → (Fin n → ℝ) → ℝ := fun f x ↦
      normalQuantile (∫ s, normalCDF (f (Fin.cons s x)) ∂gaussianReal 0 1)
    have hslice : ∀ f : (Fin (n + 1) → ℝ) → ℝ, LipschitzWith L f → ∀ x : Fin n → ℝ,
        LipschitzWith L (fun s : ℝ ↦ f (Fin.cons s x)) := by
      intro f hf x
      refine LipschitzWith.of_dist_le_mul fun s s' ↦ ?_
      exact (hf.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_cons_cons_right s s' x) L.coe_nonneg)
    have hmeas : ∀ f : (Fin (n + 1) → ℝ) → ℝ, LipschitzWith L f → ∀ x : Fin n → ℝ,
        Measurable (fun s : ℝ ↦ f (Fin.cons s x)) := fun f hf x ↦
      (hslice f hf x).continuous.measurable
    have hmem : ∀ f : (Fin (n + 1) → ℝ) → ℝ, (∀ x, |f x| ≤ K) → LipschitzWith L f →
        ∀ x : Fin n → ℝ, ∫ s, normalCDF (f (Fin.cons s x)) ∂gaussianReal 0 1 ∈
          Icc (normalCDF (-K)) (normalCDF K) := fun f hf hfl x ↦
      integral_normalCDF_mem_Icc (hmeas f hfl x) fun s ↦ hf _
    have hTb : ∀ f : (Fin (n + 1) → ℝ) → ℝ, (∀ x, |f x| ≤ K) → LipschitzWith L f →
        ∀ x, |T f x| ≤ K := fun f hf hfl x ↦ abs_normalQuantile_le (hmem f hf hfl x)
    have hTl : ∀ f : (Fin (n + 1) → ℝ) → ℝ, (∀ x, |f x| ≤ K) → LipschitzWith L f →
        LipschitzWith L' (T f) := by
      intro f hf hfl
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq]
      refine (abs_normalQuantile_sub_le (hmem f hf hfl y) (hmem f hf hfl x)).trans ?_
      have hi : ∀ z : Fin n → ℝ, Integrable (fun s ↦ normalCDF (f (Fin.cons s z)))
          (gaussianReal 0 1) := fun z ↦
        Integrable.of_bound (continuous_normalCDF.measurable.comp
          (hmeas f hfl z)).aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact abs_normalCDF_le_one _)
      have hd : |(∫ s, normalCDF (f (Fin.cons s x)) ∂gaussianReal 0 1) -
          ∫ s, normalCDF (f (Fin.cons s y)) ∂gaussianReal 0 1| ≤
          normalPDF 0 * L * dist x y := by
        rw [← integral_sub (hi x) (hi y)]
        have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
          (f := fun s ↦ normalCDF (f (Fin.cons s x)) - normalCDF (f (Fin.cons s y)))
          (C := normalPDF 0 * L * dist x y) (ae_of_all _ fun s ↦ by
            rw [Real.norm_eq_abs]
            have h1 := (lipschitzWith_normalCDF.comp hfl).dist_le_mul (Fin.cons s x) (Fin.cons s y)
            rw [Real.dist_eq] at h1
            refine h1.trans ?_
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (normalPDF_nonneg 0)]
            exact mul_le_mul_of_nonneg_left (dist_cons_cons_left s x y)
              (mul_nonneg (normalPDF_nonneg 0) L.coe_nonneg))
        simpa using this
      rw [abs_sub_comm] at hd
      have hφ := normalPDF_pos K
      calc |(∫ s, normalCDF (f (Fin.cons s x)) ∂gaussianReal 0 1) -
            ∫ s, normalCDF (f (Fin.cons s y)) ∂gaussianReal 0 1| / normalPDF K
          ≤ normalPDF 0 * L * dist x y / normalPDF K := by
            gcongr
            rwa [abs_sub_comm]
        _ = L' * dist x y := by
            show _ = (normalPDF K)⁻¹ * (normalPDF 0 * L) * dist x y
            field_simp
    have hT : ∀ x y : Fin n → ℝ, θ * T u x + (1 - θ) * T v y ≤ T w (θ • x + (1 - θ) • y) := by
      intro x y
      refine ehrhard_functional_one_dim hθ (fun s ↦ hu _) (fun s ↦ hv _) (fun s ↦ hw _)
        (hslice u hul x) (hslice v hvl y) (hslice w hwl _) fun s s' ↦ ?_
      have := h (Fin.cons s x) (Fin.cons s' y)
      rwa [cons_add_smul] at this
    have key := ih K L' (T u) (T v) (T w) (hTb u hu hul) (hTb v hv hvl) (hTb w hw hwl)
      (hTl u hu hul) (hTl v hv hvl) (hTl w hw hwl) hT
    have heq : ∀ f : (Fin (n + 1) → ℝ) → ℝ, (∀ x, |f x| ≤ K) → LipschitzWith L f →
        ∫ x, normalCDF (T f x) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
          ∫ x, normalCDF (f x) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      intro f hf hfl
      have hcont : Continuous fun x ↦ normalCDF (f x) :=
        continuous_normalCDF.comp hfl.continuous
      rw [integral_pi_succ n (Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_normalCDF_le_one _))]
      congr 1
      ext x
      exact normalCDF_normalQuantile (mem_Ioo_of_mem_Icc_normalCDF (hmem f hf hfl x))
    rwa [heq u hu hul, heq v hv hvl, heq w hw hwl] at key

end B0142
