module

public import B0049.Gaussian.Stretch
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

section Scale

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def scaleWeight (s : ℝ) (x : V) : ℝ := exp (-(s ^ 2 - 1) * ‖x‖ ^ 2 / 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaleWeight_pos (s : ℝ) (x : V) : 0 < scaleWeight s x := exp_pos _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem measurable_scaleWeight (s : ℝ) : Measurable (scaleWeight (V := V) s) := by
  unfold scaleWeight
  fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaleWeight_le_one {s : ℝ} (hs : 1 ≤ s) (x : V) : scaleWeight s x ≤ 1 := by
  unfold scaleWeight
  rw [exp_le_one_iff]
  have : 0 ≤ s ^ 2 - 1 := by nlinarith
  have : 0 ≤ (s ^ 2 - 1) * ‖x‖ ^ 2 := by positivity
  linarith

theorem integrable_scaleWeight_mul {s : ℝ} (hs : 1 ≤ s) {f : V → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) : Integrable (fun x ↦ scaleWeight s x * f x) (stdGaussian V) :=
  integrable_mul_of_abs_le_one (measurable_scaleWeight s) hf (fun x ↦ (scaleWeight_pos s x).le)
    (scaleWeight_le_one hs) hf1

end Scale

theorem integral_scaleWeight_indicator (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V], Module.finrank ℝ V = n →
    ∀ {s : ℝ}, 1 ≤ s → ∀ A : Set V, MeasurableSet A →
      ∫ x, scaleWeight s x * A.indicator 1 (s • x) ∂stdGaussian V =
        s⁻¹ ^ n * (stdGaussian V A).toReal := by
  induction n with
  | zero =>
    intro V _ _ _ _ _ hV s hs A hA
    have : Subsingleton V := Module.finrank_zero_iff.1 hV
    have hx : ∀ x : V, x = 0 := fun x ↦ Subsingleton.elim _ _
    rw [pow_zero, one_mul, ← measureReal_def, ← integral_indicator_one hA]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [hx x]
    simp [scaleWeight]
  | succ n ih =>
    intro V _ _ _ _ _ hV s hs A hA
    have : Fact (Module.finrank ℝ V = n + 1) := ⟨hV⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    set e : V := ‖v‖⁻¹ • v with he_def
    have he : ‖e‖ = 1 := by
      rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have he0 : e ≠ 0 := by
      intro h
      rw [h, norm_zero] at he
      exact zero_ne_one he
    have hW : Module.finrank ℝ (ℝ ∙ e)ᗮ = n := Submodule.finrank_orthogonal_span_singleton he0
    have hs0 : 0 < s := by linarith
    set G : (ℝ ∙ e)ᗮ → ℝ := fun w ↦ ∫ r, A.indicator 1 (r • e + (w : V)) ∂gaussianReal 0 1
      with hG
    have hGm : StronglyMeasurable G := by
      have : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ A.indicator (1 : V → ℝ) (p.1 • e + (p.2 : V))) :=
        (measurable_one.indicator hA).comp (by fun_prop)
      exact this.stronglyMeasurable.integral_prod_left'
    have hIH := integral_smul_comp_of_indicator (V := (ℝ ∙ e)ᗮ) (T := fun x ↦ s • x)
      (measurable_id.const_smul s)
      (measurable_scaleWeight s) (fun x ↦ (scaleWeight_pos s x).le) (scaleWeight_le_one hs)
      (by positivity : (0 : ℝ) ≤ s⁻¹ ^ n) (fun B hB ↦ ih (ℝ ∙ e)ᗮ hW hs B hB) hGm
    have hint : Integrable (fun x ↦ scaleWeight s x * A.indicator (1 : V → ℝ) (s • x))
        (stdGaussian V) := integrable_scaleWeight_mul hs ((measurable_one.indicator hA).comp
      ((measurable_id.const_smul s))) (fun x ↦ abs_indicator_one_le A (s • x))
    have hint2 : Integrable (A.indicator (1 : V → ℝ)) (stdGaussian V) :=
      (integrable_const 1).indicator hA
    rw [(integral_split e he hint).1, ← measureReal_def, ← integral_indicator_one hA,
      (integral_split e he hint2).1]
    have hinner : ∀ w : (ℝ ∙ e)ᗮ, ∫ t, scaleWeight s (t • e + (w : V)) *
        A.indicator 1 (s • (t • e + (w : V))) ∂gaussianReal 0 1 =
        scaleWeight s w * (s⁻¹ * G (s • w)) := by
      intro w
      have hw : ⟪e, (w : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
      have hn : ∀ t : ℝ, ‖t • e + (w : V)‖ ^ 2 = t ^ 2 + ‖(w : V)‖ ^ 2 := by
        intro t
        rw [norm_add_sq_real, real_inner_smul_left, hw, mul_zero, mul_zero, add_zero, norm_smul,
          he, mul_one, Real.norm_eq_abs, sq_abs]
      have h1 := integral_comp_mul_gaussian
        (fun r ↦ A.indicator (1 : V → ℝ) (r • e + ((s • w : (ℝ ∙ e)ᗮ) : V))) hs0
      simp only [smul_eq_mul] at h1
      have hGs : G (s • w) =
          ∫ r, A.indicator (1 : V → ℝ) (r • e + ((s • w : (ℝ ∙ e)ᗮ) : V)) ∂gaussianReal 0 1 := rfl
      rw [hGs, ← h1, ← integral_const_mul]
      congr 1
      ext t
      have e1 : scaleWeight s (t • e + (w : V)) =
          scaleWeight s w * exp (-(s ^ 2 - 1) * t ^ 2 / 2) := by
        simp only [scaleWeight]
        rw [hn, ← exp_add]
        congr 1
        simp only [Submodule.norm_coe]
        ring
      have e2 : s • (t • e + (w : V)) = (s * t) • e + ((s • w : (ℝ ∙ e)ᗮ) : V) := by
        rw [smul_add, smul_smul, Submodule.coe_smul]
      rw [e1, e2]
      ring
    simp_rw [hinner]
    have h2 : ∫ w : (ℝ ∙ e)ᗮ, scaleWeight s w * (s⁻¹ * G (s • w)) ∂stdGaussian (ℝ ∙ e)ᗮ =
        s⁻¹ * ∫ w : (ℝ ∙ e)ᗮ, scaleWeight s w • G (s • w) ∂stdGaussian (ℝ ∙ e)ᗮ := by
      rw [← integral_const_mul]
      congr 1
      ext w
      rw [smul_eq_mul]
      ring
    rw [h2, hIH, smul_eq_mul, pow_succ]
    ring

theorem integrable_norm_sq_stdGaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Integrable (fun x : V ↦ ‖x‖ ^ 2) (stdGaussian V) := by
  have h : MemLp (id : V → V) ((2 : ℕ) : ℝ≥0∞) (stdGaussian V) := by
    simpa using ProbabilityTheory.IsGaussian.memLp_two_id (μ := stdGaussian V)
  simpa using h.integrable_norm_pow two_ne_zero

theorem hasDerivAt_scaleWeight_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : V) : HasDerivAt (fun s ↦ scaleWeight s x) (-‖x‖ ^ 2) 1 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 - 1) * ‖x‖ ^ 2 / 2) (-‖x‖ ^ 2) 1 := by
    have := (((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).neg.mul_const (‖x‖ ^ 2)).div_const 2
    convert this using 1
    norm_num
    ring
  have h2 := h1.exp
  have h3 : exp (-(1 ^ 2 - 1) * ‖x‖ ^ 2 / 2) * -‖x‖ ^ 2 = -‖x‖ ^ 2 := by simp
  rw [h3] at h2
  exact h2

theorem tendsto_one_sub_div_sub_one {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 1) (hf1 : f 1 = 1) :
    Tendsto (fun s ↦ (1 - f s) / (s - 1)) (𝓝[>] 1) (𝓝 (-d)) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).neg.mono_left
    (nhdsWithin_mono _ fun s hs ↦ mem_compl_singleton_iff.2 (ne_of_gt (mem_Ioi.1 hs)))
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [slope_def_field, hf1]
  ring

theorem setIntegral_norm_sq_cone {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : Set V} (hF : MeasurableSet F)
    (hcone : ∀ x ∈ F, ∀ t : ℝ, 0 < t → t • x ∈ F) :
    ∫ x in F, ‖x‖ ^ 2 ∂stdGaussian V = Module.finrank ℝ V * (stdGaussian V F).toReal := by
  set n := Module.finrank ℝ V
  set γF := (stdGaussian V F).toReal
  have hmem : ∀ {s : ℝ}, 0 < s → ∀ x : V, s • x ∈ F ↔ x ∈ F := by
    intro s hs x
    refine ⟨fun h ↦ ?_, fun h ↦ hcone x h s hs⟩
    have := hcone _ h s⁻¹ (inv_pos.2 hs)
    rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
  have hΨ : ∀ s : ℝ, 1 ≤ s →
      ∫ x, scaleWeight s x * F.indicator 1 x ∂stdGaussian V = s⁻¹ ^ n * γF := by
    intro s hs
    rw [← integral_scaleWeight_indicator _ V rfl hs F hF]
    congr 1
    ext x
    congr 1
    by_cases h : x ∈ F
    · simp [indicator, h, (hmem (by linarith) x).2 h]
    · have : s • x ∉ F := fun h' ↦ h ((hmem (by linarith) x).1 h')
      simp [indicator, h, this]
  have hindm : Measurable (F.indicator (1 : V → ℝ)) := measurable_one.indicator hF
  have hQ : ∀ s : ℝ, 1 < s →
      ∫ x, F.indicator (fun x ↦ (1 - scaleWeight s x) / (s - 1)) x ∂stdGaussian V =
        (1 - s⁻¹ ^ n) / (s - 1) * γF := by
    intro s hs
    have e : (fun x ↦ F.indicator (fun x ↦ (1 - scaleWeight s x) / (s - 1)) x) =
        fun x ↦ (s - 1)⁻¹ * (F.indicator 1 x - scaleWeight s x * F.indicator 1 x) := by
      ext x
      by_cases h : x ∈ F
      · simp [indicator, h, div_eq_inv_mul]
      · simp [indicator, h]
    have i1 : Integrable (F.indicator (1 : V → ℝ)) (stdGaussian V) :=
      (integrable_const 1).indicator hF
    have i2 : Integrable (fun x ↦ scaleWeight s x * F.indicator (1 : V → ℝ) x) (stdGaussian V) :=
      integrable_scaleWeight_mul hs.le hindm (abs_indicator_one_le F)
    rw [e, integral_const_mul, integral_sub i1 i2,
      integral_indicator_one hF, hΨ s hs.le, measureReal_def]
    field_simp
    simp only [γF]
    ring
  have hlim1 : Tendsto (fun s ↦ ∫ x, F.indicator (fun x ↦ (1 - scaleWeight s x) / (s - 1)) x
      ∂stdGaussian V) (𝓝[>] 1) (𝓝 (∫ x, F.indicator (fun x ↦ ‖x‖ ^ 2) x ∂stdGaussian V)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 3 / 2 * ‖x‖ ^ 2)
      (Eventually.of_forall fun s ↦ ?_) ?_ (integrable_norm_sq_stdGaussian.const_mul _)
      (ae_of_all _ fun x ↦ ?_)
    · exact ((((measurable_scaleWeight s).const_sub 1).div_const _).indicator
        hF).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
      refine ae_of_all _ fun x ↦ ?_
      by_cases h : x ∈ F
      · rw [indicator_of_mem h, Real.norm_eq_abs]
        have hs1 : 0 < s - 1 := by linarith [hs.1]
        set z := (s ^ 2 - 1) * ‖x‖ ^ 2 / 2
        have hz : 0 ≤ z := by
          have : 0 ≤ s ^ 2 - 1 := by nlinarith [hs.1]
          positivity
        have hw : scaleWeight s x = exp (-z) := by
          simp only [scaleWeight, z]
          congr 1
          ring
        have h1 : 1 - z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
        have h2 : exp (-z) ≤ 1 := exp_le_one_iff.2 (by linarith)
        rw [hw, abs_of_nonneg (div_nonneg (by linarith) hs1.le), div_le_iff₀ hs1]
        have : z = (s - 1) * ((s + 1) * ‖x‖ ^ 2 / 2) := by
          simp only [z]
          ring
        have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
        nlinarith [hs.2]
      · rw [indicator_of_notMem h, norm_zero]
        positivity
    · by_cases h : x ∈ F
      · simp only [indicator_of_mem h]
        have := tendsto_one_sub_div_sub_one (hasDerivAt_scaleWeight_one x) (by simp [scaleWeight])
        simpa using this
      · simp only [indicator_of_notMem h]
        exact tendsto_const_nhds
  have hlim2 : Tendsto (fun s : ℝ ↦ (1 - s⁻¹ ^ n) / (s - 1) * γF) (𝓝[>] 1) (𝓝 (n * γF)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ n) (-(n : ℝ)) 1 := by
      have := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow n
      convert this using 1
      simp
    have := (tendsto_one_sub_div_sub_one hd (by simp)).mul_const γF
    simpa using this
  have hlim1' : Tendsto (fun s : ℝ ↦ (1 - s⁻¹ ^ n) / (s - 1) * γF) (𝓝[>] 1)
      (𝓝 (∫ x, F.indicator (fun x ↦ ‖x‖ ^ 2) x ∂stdGaussian V)) := by
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact hQ s hs
  rw [← integral_indicator hF]
  exact tendsto_nhds_unique hlim1' hlim2

end B0049
