module

public import B0135.Coinduction.Invariant
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace B0135

open MeasureTheory Filter Set

variable {H A : Type*} [Group H] [MeasurableSpace A]

theorem measurePreserving_shift {μ : Measure (H → A)} (hμ : IsShiftInvariant μ) (h : H) :
    MeasurePreserving (shift h) μ μ :=
  ⟨measurable_shift h, hμ h⟩

theorem eq_of_norm_le_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set F} (hK : Convex ℝ K) {m m' : F} (hm : m ∈ K)
    (hm' : m' ∈ K) (hmin : ∀ w ∈ K, ‖m‖ ≤ ‖w‖) (hle : ‖m'‖ ≤ ‖m‖) : m' = m := by
  have hmid : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • m' ∈ K :=
    hK hm hm' (by norm_num) (by norm_num) (by norm_num)
  have h1 := hmin _ hmid
  have h2 : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • m' = (1 / 2 : ℝ) • (m + m') := by
    rw [smul_add]
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have hpar := parallelogram_law_with_norm ℝ m m'
  have hle2 : ‖m'‖ * ‖m'‖ ≤ ‖m‖ * ‖m‖ := mul_self_le_mul_self (norm_nonneg _) hle
  have hsum : 2 * ‖m‖ ≤ ‖m + m'‖ := by linarith
  have hsum2 : (2 * ‖m‖) * (2 * ‖m‖) ≤ ‖m + m'‖ * ‖m + m'‖ :=
    mul_self_le_mul_self (by positivity) hsum
  have hsq : ‖m - m'‖ * ‖m - m'‖ ≤ 0 := by nlinarith
  have : ‖m - m'‖ = 0 := by nlinarith [norm_nonneg (m - m')]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

variable (μ : Measure (H → A)) [IsProbabilityMeasure μ]

omit [Group H] [IsProbabilityMeasure μ] in
theorem norm_sq_eq_integral_of_ae_eq (w : Lp ℝ 2 μ) {f : (H → A) → ℝ} (hw : w =ᵐ[μ] f) :
    ‖w‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx
  rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]

omit [Group H] [IsProbabilityMeasure μ] in
theorem coeFn_finsetSum_smul {ι : Type*} (s : Finset ι) (t : ι → ℝ) (v : ι → Lp ℝ 2 μ)
    (f : ι → (H → A) → ℝ) (hv : ∀ i, v i =ᵐ[μ] f i) :
    ⇑(∑ i ∈ s, t i • v i) =ᵐ[μ] fun x => ∑ i ∈ s, t i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (t a • v a) (∑ i ∈ s, t i • v i), Lp.coeFn_smul (t a) (v a),
      hv a, ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha, smul_eq_mul]

theorem integral_comp_shift {μ : Measure (H → A)} (hμ : IsShiftInvariant μ) (h : H)
    {F : (H → A) → ℝ} (hF : Measurable F) : ∫ x, F (shift h x) ∂μ = ∫ x, F x ∂μ := by
  rw [← integral_map (measurable_shift h).aemeasurable hF.aestronglyMeasurable, hμ h]

theorem exists_convex_average_close [Countable H] (hμ : IsShiftInvariant μ)
    (herg : IsShiftErgodic μ) {F : (H → A) → ℝ} (hFm : Measurable F) (hF : ∀ x, |F x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (s : Finset ι) (t : ι → ℝ) (k : ι → H), (∀ i ∈ s, 0 ≤ t i) ∧
      ∑ i ∈ s, t i = 1 ∧
      ∫ x, (∑ i ∈ s, t i * F (shift (k i) x) - ∫ y, F y ∂μ) ^ 2 ∂μ < δ := by
  classical
  set c := ∫ y, F y ∂μ with hc_def
  set φ : H → (H → A) → ℝ := fun k x => F (shift k x) - c with hφ_def
  have hφm : ∀ k, Measurable (φ k) := fun k =>
    (hFm.comp (measurable_shift k)).sub measurable_const
  have hFint : Integrable F μ :=
    (MemLp.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hF x) : MemLp F 1 μ).integrable le_rfl
  have hφL : ∀ k, MemLp (φ k) 2 μ := fun k =>
    MemLp.of_bound (hφm k).aestronglyMeasurable (1 + |c|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hF _) le_rfl))
  have hφint : ∀ k, ∫ x, φ k x ∂μ = 0 := by
    intro k
    rw [hφ_def]
    simp only
    rw [integral_sub
      (((measurePreserving_shift hμ k).integrable_comp_of_integrable hFint).congr ?_)
      (integrable_const c), integral_comp_shift hμ k hFm, integral_const, smul_eq_mul]
    · simp [hc_def]
    · rfl
  set v : H → Lp ℝ 2 μ := fun k => (hφL k).toLp (φ k) with hv_def
  set S := convexHull ℝ (range v) with hS_def
  set K := closure S with hK_def
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hKne : K.Nonempty := ⟨v 1, subset_closure (subset_convexHull ℝ _ ⟨1, rfl⟩)⟩
  have hKcomp : IsComplete K := isClosed_closure.isComplete
  obtain ⟨m, hmK, hmmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv 0
  have hmin : ∀ w ∈ K, ‖m‖ ≤ ‖w‖ := by
    intro w hw
    have h := ciInf_le (f := fun w : K => ‖0 - (w : Lp ℝ 2 μ)‖)
      ⟨0, by rintro _ ⟨w', rfl⟩; exact norm_nonneg _⟩ ⟨w, hw⟩
    rw [← hmmin, zero_sub, zero_sub, norm_neg, norm_neg] at h
    exact h
  set U : H → (Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) := fun h =>
    Lp.compMeasurePreservingₗᵢ ℝ (shift h) (measurePreserving_shift hμ h) with hU_def
  have hUapp : ∀ h (w : Lp ℝ 2 μ), ⇑(U h w) =ᵐ[μ] ⇑w ∘ shift h := fun h w =>
    Lp.coeFn_compMeasurePreserving w (measurePreserving_shift hμ h)
  have hUv : ∀ h k, U h (v k) = v (k * h) := by
    intro h k
    apply Lp.ext
    have e2 : ⇑(v k) ∘ shift h =ᵐ[μ] φ k ∘ shift h :=
      (measurePreserving_shift hμ h).quasiMeasurePreserving.ae_eq_comp (hφL k).coeFn_toLp
    have e4 : φ k ∘ shift h = φ (k * h) := by
      funext x
      simp [hφ_def, shift_shift]
    rw [e4] at e2
    exact (hUapp h (v k)).trans (e2.trans (hφL (k * h)).coeFn_toLp.symm)
  have hUK : ∀ h, ∀ w ∈ K, U h w ∈ K := by
    intro h w hw
    have hrange : ⇑(U h) '' range v ⊆ range v := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k * h, (hUv h k).symm⟩
    have hSS : ⇑(U h) '' S ⊆ S := by
      have himg := (U h).toLinearMap.image_convexHull (range v)
      have hcoe : ⇑(U h).toLinearMap = ⇑(U h) := rfl
      rw [hcoe] at himg
      rw [hS_def, himg]
      exact convexHull_mono hrange
    exact closure_mono hSS (image_closure_subset_closure_image (U h).continuous ⟨w, hw, rfl⟩)
  have hUm : ∀ h, U h m = m := fun h =>
    eq_of_norm_le_of_forall_norm_le hKconv hmK (hUK h m hmK) hmin (le_of_eq ((U h).norm_map m))
  set one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) with hone_def
  have hinner : ∀ (w : Lp ℝ 2 μ) {f : (H → A) → ℝ}, w =ᵐ[μ] f →
      inner ℝ one w = ∫ x, f x ∂μ := by
    intro w f hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, (memLp_const (1 : ℝ) : MemLp (fun _ : H → A => (1 : ℝ)) 2 μ).coeFn_toLp]
      with x h1 h2
    rw [h1, h2]
    simp
  set Z := {w : Lp ℝ 2 μ | inner ℝ one w = 0} with hZ_def
  have hZconv : Convex ℝ Z := by
    intro x hx y hy a b _ _ _
    simp only [hZ_def, mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
    ring
  have hZclosed : IsClosed Z := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hvZ : range v ⊆ Z := by
    rintro _ ⟨k, rfl⟩
    show inner ℝ one (v k) = 0
    rw [hinner (v k) (hφL k).coeFn_toLp, hφint k]
  have hKZ : K ⊆ Z := closure_minimal (convexHull_min hvZ hZconv) hZclosed
  have hm0 : m = 0 := by
    have hMm : Measurable ⇑m := (Lp.stronglyMeasurable m).measurable
    have hinvM : ∀ h : H, ⇑m ∘ shift h =ᵐ[μ] ⇑m := by
      intro h
      have e := hUapp h m
      rw [hUm h] at e
      exact e.symm
    obtain ⟨c', hc'⟩ := exists_ae_eq_const_of_invariant μ herg hMm hinvM
    have hmZ : inner ℝ one m = 0 := hKZ hmK
    rw [hinner m hc', integral_const, smul_eq_mul] at hmZ
    rw [probReal_univ, one_mul] at hmZ
    apply Lp.ext
    filter_upwards [hc', Lp.coeFn_zero ℝ 2 μ] with x h1 h2
    rw [h1, h2, hmZ]
    rfl
  rw [hm0] at hmK
  obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.1 hmK (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  rw [dist_zero_left] at hb
  rw [hS_def, convexHull_eq] at hbS
  obtain ⟨ι, s, t, z, ht0, ht1, hz, hcm⟩ := hbS
  have hz' : ∀ i ∈ s, ∃ k, v k = z i := fun i hi => hz i hi
  choose! k hk using hz'
  refine ⟨ι, s, t, k, ht0, ht1, ?_⟩
  have hbsum : b = ∑ i ∈ s, t i • v (k i) := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ ht1]
    exact Finset.sum_congr rfl fun i hi => by rw [hk i hi]
  have hcoe := coeFn_finsetSum_smul μ s t (fun i => v (k i)) (fun i => φ (k i))
    (fun i => (hφL (k i)).coeFn_toLp)
  rw [← hbsum] at hcoe
  have hnorm := norm_sq_eq_integral_of_ae_eq μ b hcoe
  have hfun : (fun x => (∑ i ∈ s, t i * φ (k i) x) ^ 2) =
      fun x => (∑ i ∈ s, t i * F (shift (k i) x) - c) ^ 2 := by
    funext x
    congr 1
    simp only [hφ_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht1, one_mul]
  rw [hfun] at hnorm
  rw [← hnorm]
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
  calc ‖b‖ ^ 2 < Real.sqrt δ ^ 2 := by
        exact pow_lt_pow_left₀ hb hb0 (by norm_num)
    _ = δ := Real.sq_sqrt hδ.le

end B0135
