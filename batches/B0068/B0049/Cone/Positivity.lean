module

public import B0049.Comparison.Moments
public import B0049.Cone.Polyhedral

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem eq_of_integral_mul_phi_eq_zero {g : ℝ → ℝ} (hg : Monotone g) (hg0 : ∀ t, 0 ≤ g t)
    (hg1 : ∀ t, g t ≤ 1) (h : ∫ t, t * (phi t * g t) = 0) (t : ℝ) : g t = g 0 := by
  have hint := integrable_pow_mul_phi_mul hg.measurable hg0 hg1 1
  simp only [pow_one] at hint
  obtain ⟨hneg, hsplit⟩ := integral_mul_phi_mul_eq hint
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ -t * (phi t * g (-t)) + t * (phi t * g t) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hle : g (-t) ≤ g t := hg (by linarith)
    have hp := phi_pos t
    nlinarith [mul_nonneg (mul_nonneg ht'.le hp.le) (sub_nonneg.2 hle)]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn) (hneg.add hint.integrableOn)).1
    (by rw [← hsplit, h])
  have hex : ∀ M : ℝ, ∃ s, M < s ∧ g s = g (-s) := by
    intro M
    have hne : (volume.restrict (Ioi (max M 0))) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    have : (ae (volume.restrict (Ioi (max M 0)))).NeBot := ae_neBot.2 hne
    have h2 : ∀ᵐ s ∂volume.restrict (Ioi (max M 0)),
        -s * (phi s * g (-s)) + s * (phi s * g s) = 0 ∧ s ∈ Ioi (max M 0) := by
      have := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_max_right M 0)) hae
      filter_upwards [this, ae_restrict_mem measurableSet_Ioi] with s hs hsI
      exact ⟨hs, hsI⟩
    obtain ⟨s, hs, hsI⟩ := h2.exists
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_right M 0) hsI
    refine ⟨s, lt_of_le_of_lt (le_max_left M 0) hsI, ?_⟩
    have hp := phi_pos s
    have : s * phi s * (g s - g (-s)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (mul_pos hs0 hp).ne'
    · linarith
  obtain ⟨s, hs, hgs⟩ := hex |t|
  have h1 : g (-s) ≤ g t := hg (by linarith [neg_abs_le t])
  have h2 : g t ≤ g s := hg (by linarith [le_abs_self t])
  have h3 : g (-s) ≤ g 0 := hg (by linarith [abs_nonneg t])
  have h4 : g 0 ≤ g s := hg (by linarith [abs_nonneg t])
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem neg_mem_of_inner_eq_zero {K : Set E} (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hKcone : ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t • y ∈ K) (hK : 0 < stdGaussian E K) {x : E}
    (hx : x ∈ K) (h0 : ⟪x, ∫ y in K, y ∂stdGaussian E⟫ = 0) : -x ∈ K := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set e := ‖x‖⁻¹ • x with hedef
  have he : ‖e‖ = 1 := by rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have heK : e ∈ K := hKcone x hx _ (inv_nonneg.2 hn.le)
  have hxe : x = ‖x‖ • e := by rw [hedef, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hid : Integrable (fun y : E ↦ y) ((stdGaussian E).restrict K) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).integrableOn
  have he0 : ∫ t, t * (phi t * sectionMass K e t) = 0 := by
    have h1 : ⟪e, ∫ y in K, y ∂stdGaussian E⟫ = 0 := by
      rw [hedef, real_inner_smul_left, h0, mul_zero]
    rw [← integral_inner hid] at h1
    have h2 := section_moments hKc he 1
    simp only [pow_one] at h2
    rw [← h2]
    exact h1
  have hconst := eq_of_integral_mul_phi_eq_zero (sectionMass_mono hKconv hKcone heK)
    (sectionMass_nonneg K e) (sectionMass_le_one K e) he0
  have hmass : (stdGaussian E K).toReal = sectionMass K e 0 := by
    rw [section_mass hKc he]
    have : (fun t ↦ phi t * sectionMass K e t) = fun t ↦ phi t * sectionMass K e 0 := by
      ext t
      rw [hconst t]
    rw [this, integral_mul_const, integral_phi, one_mul]
  have hpos : 0 < sectionMass K e 0 := by
    rw [← hmass]
    exact ENNReal.toReal_pos hK.ne' (measure_ne_top _ _)
  set S : ℕ → Set (ℝ ∙ e)ᗮ := fun k ↦ {w | (-(k : ℝ)) • e + (w : E) ∈ K} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ (hKc.preimage (by fun_prop)).measurableSet
  have hS0' : S 0 = {w : (ℝ ∙ e)ᗮ | (0 : ℝ) • e + (w : E) ∈ K} := by
    ext w
    simp [hSdef]
  have hS0 : ∀ k, S k ⊆ S 0 := by
    intro k w hw
    rw [hS0']
    simp only [hSdef, mem_ofPred_eq] at hw ⊢
    have := cone_add_mem hKconv hKcone hw (hKcone e heK k (Nat.cast_nonneg k))
    rwa [add_right_comm, ← add_smul, neg_add_cancel] at this
  have hmeasS : ∀ k, stdGaussian (ℝ ∙ e)ᗮ (S k) = stdGaussian (ℝ ∙ e)ᗮ (S 0) := by
    intro k
    have h1 : sectionMass K e (-(k : ℝ)) = sectionMass K e 0 := hconst _
    unfold sectionMass at h1
    rw [← hS0'] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
  have hdiff : ∀ k, stdGaussian (ℝ ∙ e)ᗮ (S 0 \ S k) = 0 := by
    intro k
    rw [measure_sdiff (hS0 k) (hSm k).nullMeasurableSet (measure_ne_top _ _), hmeasS k, tsub_self]
  obtain ⟨w, hw⟩ : (⋂ k, S k).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : S 0 ⊆ ⋃ k, (S 0 \ S k) := by
      intro y hy
      have : y ∉ ⋂ k, S k := by
        rw [hemp]
        exact notMem_empty y
      rw [mem_iInter] at this
      push Not at this
      obtain ⟨k, hk⟩ := this
      exact mem_iUnion.2 ⟨k, hy, hk⟩
    have hz : stdGaussian (ℝ ∙ e)ᗮ (S 0) = 0 := measure_mono_null hsub (measure_iUnion_null hdiff)
    have h2 : sectionMass K e 0 = 0 := by
      unfold sectionMass
      rw [← hS0', hz, ENNReal.toReal_zero]
    linarith
  have hseq : ∀ k : ℕ, -e + ((k : ℝ) + 1)⁻¹ • (w : E) ∈ K := by
    intro k
    have hk := mem_iInter.1 hw (k + 1)
    simp only [hSdef, mem_ofPred_eq] at hk
    have := hKcone _ hk (((k : ℝ) + 1)⁻¹) (by positivity)
    convert this using 1
    rw [smul_add, smul_smul, Nat.cast_add, Nat.cast_one, mul_neg,
      inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0), neg_smul, one_smul]
  have hlim : Tendsto (fun k : ℕ ↦ -e + ((k : ℝ) + 1)⁻¹ • (w : E)) atTop (𝓝 (-e)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (w : E)) atTop (𝓝 ((0 : ℝ) • (w : E))) :=
      h1.smul_const (w : E)
    rw [zero_smul] at h2
    have h3 := (tendsto_const_nhds (x := -e)).add h2
    rwa [add_zero] at h3
  have hneg_e : -e ∈ K := hKc.mem_of_tendsto hlim (Eventually.of_forall hseq)
  rw [hxe, ← smul_neg]
  exact hKcone _ hneg_e _ hn.le

theorem inner_setIntegral_polyCone_pos {N : ℕ} {u : Fin N → E} (hu : ∀ j, u j ≠ 0)
    (hK : 0 < stdGaussian E (polyCone u)) (j : Fin N) :
    0 < ⟪u j, ∫ y in polyCone u, y ∂stdGaussian E⟫ := by
  have hKm : MeasurableSet (polyCone u) := (isClosed_polyCone u).measurableSet
  have hid : Integrable (fun y : E ↦ y) (stdGaussian E) := IsGaussian.integrable_id
  rw [← integral_inner hid.integrableOn,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hKm fun y hy ↦ hy j)
      (hid.const_inner (u j)).integrableOn]
  have hsub : polyCone u \ {y | ⟪u j, y⟫ = 0} ⊆
      Function.support (fun y ↦ ⟪u j, y⟫) ∩ polyCone u := fun y hy ↦ ⟨hy.2, hy.1⟩
  calc 0 < stdGaussian E (polyCone u) := hK
    _ = stdGaussian E (polyCone u \ {y | ⟪u j, y⟫ = 0}) :=
        (measure_sdiff_null (stdGaussian_inner_eq_zero (hu j))).symm
    _ ≤ _ := measure_mono hsub

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_mem_polyCone_iff {N : ℕ} {u₀ : Fin N → E} {x : E}
    (hx : ∀ j, ⟪u₀ j, x⟫ ≠ 0) :
    ∀ᶠ u in 𝓝 u₀, (x ∈ polyCone u ↔ x ∈ polyCone u₀) := by
  have : ∀ j, ∀ᶠ u in 𝓝 u₀, (0 ≤ ⟪u j, x⟫ ↔ 0 ≤ ⟪u₀ j, x⟫) := by
    intro j
    have hc : ContinuousAt (fun u : Fin N → E ↦ ⟪u j, x⟫) u₀ :=
      ((continuous_apply j).inner continuous_const).continuousAt
    rcases lt_or_gt_of_ne (hx j) with h | h
    · filter_upwards [hc.eventually (eventually_lt_nhds h)] with u hu'
      exact ⟨fun h' ↦ absurd h' (not_le.2 hu'), fun h' ↦ absurd h' (not_le.2 h)⟩
    · filter_upwards [hc.eventually (eventually_gt_nhds h)] with u hu'
      exact ⟨fun _ ↦ h.le, fun _ ↦ hu'.le⟩
  filter_upwards [eventually_all.2 this] with u hu'
  exact forall_congr' hu'

theorem continuousAt_gaussianMass_polyCone {N : ℕ} {u₀ : Fin N → E} (hu : ∀ j, u₀ j ≠ 0) :
    ContinuousAt (fun u : Fin N → E ↦ gaussianMass (polyCone u)) u₀ := by
  have e : (fun u : Fin N → E ↦ gaussianMass (polyCone u)) =
      fun u ↦ ∫ x, (polyCone u).indicator (1 : E → ℝ) x ∂stdGaussian E := by
    ext u
    rw [integral_indicator_one (isClosed_polyCone u).measurableSet, gaussianMass, measureReal_def]
  rw [e]
  refine continuousAt_of_dominated (bound := fun _ ↦ 1)
    (Eventually.of_forall fun u ↦ (measurable_const.indicator
      (isClosed_polyCone u).measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun x ↦ ?_) (integrable_const 1) ?_
  · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  · filter_upwards [ae_inner_ne_zero hu] with x hx
    refine ContinuousAt.congr (f := fun _ ↦ (polyCone u₀).indicator (1 : E → ℝ) x)
      continuousAt_const ?_
    filter_upwards [eventually_mem_polyCone_iff hx] with u hu'
    by_cases hxu : x ∈ polyCone u₀
    · rw [indicator_of_mem hxu, indicator_of_mem (hu'.2 hxu)]
    · rw [indicator_of_notMem hxu, indicator_of_notMem fun h ↦ hxu (hu'.1 h)]

theorem continuousAt_scaledFirstMoment_polyCone {N : ℕ} {u₀ : Fin N → E} (hu : ∀ j, u₀ j ≠ 0) :
    ContinuousAt (fun u : Fin N → E ↦ scaledFirstMoment (polyCone u)) u₀ := by
  have hid : Integrable (fun x : E ↦ x) (stdGaussian E) := IsGaussian.integrable_id
  have e : (fun u : Fin N → E ↦ scaledFirstMoment (polyCone u)) =
      fun u ↦ √(2 * π) • ∫ x, (polyCone u).indicator (fun x ↦ x) x ∂stdGaussian E := by
    ext u
    rw [scaledFirstMoment, gaussianFirstMoment,
      integral_indicator (isClosed_polyCone u).measurableSet]
  rw [e]
  refine ContinuousAt.const_smul ?_ _
  refine continuousAt_of_dominated (bound := fun x ↦ ‖x‖)
    (Eventually.of_forall fun u ↦ (hid.indicator
      (isClosed_polyCone u).measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
    hid.norm ?_
  filter_upwards [ae_inner_ne_zero hu] with x hx
  refine ContinuousAt.congr (f := fun _ ↦ (polyCone u₀).indicator (fun x : E ↦ x) x)
    continuousAt_const ?_
  filter_upwards [eventually_mem_polyCone_iff hx] with u hu'
  by_cases hxu : x ∈ polyCone u₀
  · rw [indicator_of_mem hxu, indicator_of_mem (hu'.2 hxu)]
  · rw [indicator_of_notMem hxu, indicator_of_notMem fun h ↦ hxu (hu'.1 h)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_polyCone_eq_of_eq {N : ℕ} (u : Fin N → E) {i j : Fin N} (hij : i ≠ j)
    (h : u i = u j) :
    ∃ u' : Fin (N - 1) → E, (∀ k, ∃ l, u' k = u l) ∧ polyCone u' = polyCone u := by
  set φ : Fin (N - 1) → Fin N := fun k ↦
    if (k : ℕ) < j then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩ with hφ
  have hsurj : ∀ l : Fin N, l ≠ j → ∃ k, φ k = l := by
    intro l hl
    have hl' : (l : ℕ) ≠ j := fun h ↦ hl (Fin.ext h)
    by_cases hlt : (l : ℕ) < j
    · refine ⟨⟨l, by omega⟩, Fin.ext ?_⟩
      simp only [hφ, Fin.val_mk, hlt, ↓reduceIte]
    · refine ⟨⟨l - 1, by omega⟩, Fin.ext ?_⟩
      have : ¬ (l : ℕ) - 1 < j := by omega
      simp only [hφ, Fin.val_mk, this, ↓reduceIte]
      omega
  refine ⟨fun k ↦ u (φ k), fun k ↦ ⟨φ k, rfl⟩, ?_⟩
  ext y
  simp only [polyCone, mem_ofPred_eq]
  constructor
  · intro hy l
    by_cases hl : l = j
    · obtain ⟨k, hk⟩ := hsurj i hij
      rw [hl, ← h, ← hk]
      exact hy k
    · obtain ⟨k, hk⟩ := hsurj l hl
      rw [← hk]
      exact hy k
  · intro hy k
    exact hy _

end B0049
