module

public import B0172.Gaussian.Density
public import B0172.Gaussian.Partition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem setLIntegral_norm_of_cone (hn : 0 < n) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) (hc : ∀ x ∈ T, ∀ c : ℝ, 0 < c → c • x ∈ T) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x in T, h ‖x‖ = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (Subtype.val ⁻¹' T) * ∫⁻ r, h r.1 ∂Measure.volumeIoiPow
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hT' : MeasurableSet (Subtype.val ⁻¹' T : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    measurable_subtype_coe hT
  calc ∫⁻ x in T, h ‖x‖ = ∫⁻ x, T.indicator (fun y ↦ h ‖y‖) x := (lintegral_indicator hT _).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), T.indicator (fun y ↦ h ‖y‖) x.1
          ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          (Subtype.val ⁻¹' T).indicator 1 (homeomorphUnitSphereProd _ x).1 *
            h (homeomorphUnitSphereProd _ x).2.1 ∂(volume.comap Subtype.val) := by
      refine lintegral_congr fun x ↦ ?_
      obtain ⟨x, hx⟩ := x
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hiff : ‖x‖⁻¹ • x ∈ T ↔ x ∈ T := by
        refine ⟨fun h' ↦ ?_, fun h' ↦ hc _ h' _ (inv_pos.2 hx0)⟩
        have := hc _ h' ‖x‖ hx0
        rwa [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul] at this
      by_cases hxT : x ∈ T <;>
        simp [homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe, hiff, hxT]
    _ = ∫⁻ q, (Subtype.val ⁻¹' T).indicator 1 q.1 * h q.2.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) :=
      hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
        (fun q ↦ (Subtype.val ⁻¹' T).indicator 1 q.1 * h q.2.1)
    _ = _ := by
      refine (lintegral_prod_mul (f := (Subtype.val ⁻¹' T).indicator 1)
        (g := fun r : Ioi (0 : ℝ) ↦ h r.1) ?_ ?_).trans ?_
      · exact (measurable_one.indicator hT').aemeasurable
      · exact (hh.comp measurable_subtype_coe).aemeasurable
      · rw [lintegral_indicator_one hT']

theorem setLIntegral_stdGaussian_norm_of_cone (hn : 0 < n) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) (hc : ∀ x ∈ T, ∀ c : ℝ, 0 < c → c • x ∈ T) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x in T, h ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (Subtype.val ⁻¹' T) *
        ∫⁻ r, ENNReal.ofReal (((√(2 * π)) ^ n)⁻¹ * exp (-r.1 ^ 2 / 2)) * h r.1
          ∂Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) := by
  rw [stdGaussian_eq_withDensity, setLIntegral_withDensity_eq_setLIntegral_mul _
    continuous_gaussianDensity.measurable.ennreal_ofReal (g := fun x ↦ h ‖x‖)
    (hh.comp measurable_norm) hT]
  have hc0 : Continuous fun r : ℝ ↦ ((√(2 * π)) ^ n)⁻¹ * exp (-r ^ 2 / 2) := by fun_prop
  have hm : Measurable fun r : ℝ ↦ ENNReal.ofReal (((√(2 * π)) ^ n)⁻¹ * exp (-r ^ 2 / 2)) :=
    hc0.measurable.ennreal_ofReal
  exact setLIntegral_norm_of_cone hn hT hc (hm.mul hh)

theorem setIntegral_norm_of_cone (hn : 0 < n) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) (hc : ∀ x ∈ T, ∀ c : ℝ, 0 < c → c • x ∈ T) :
    ∫ x in T, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real T *
        ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hu : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), ∀ c : ℝ, 0 < c → c • x ∈ univ :=
    fun _ _ _ _ ↦ mem_univ _
  have h0 := setLIntegral_stdGaussian_norm_of_cone hn hT hc (h := fun _ ↦ 1) measurable_const
  have h1 := setLIntegral_stdGaussian_norm_of_cone hn hT hc (h := fun r ↦ ENNReal.ofReal r)
    ENNReal.measurable_ofReal
  have h2 := setLIntegral_stdGaussian_norm_of_cone hn MeasurableSet.univ hu (h := fun _ ↦ 1)
    measurable_const
  have h3 := setLIntegral_stdGaussian_norm_of_cone hn MeasurableSet.univ hu
    (h := fun r ↦ ENNReal.ofReal r) ENNReal.measurable_ofReal
  simp only [mul_one, Measure.restrict_univ, lintegral_one,
    Measure.restrict_apply_univ, measure_univ] at h0 h1 h2 h3
  have e : ∀ a b c d : ℝ≥0∞, 1 = c * d → a * b = a * d * (c * b) := fun a b c d h ↦ by
    calc a * b = a * b * 1 := (mul_one _).symm
      _ = a * b * (c * d) := by rw [h]
      _ = a * d * (c * b) := by ring
  have key : ∫⁻ x in T, ENNReal.ofReal ‖x‖ ∂γ = γ T * ∫⁻ x, ENNReal.ofReal ‖x‖ ∂γ := by
    rw [h1, h0, h3]
    exact e _ _ _ _ h2
  have hint : Integrable (fun x ↦ ‖x‖) γ := integrable_id_stdGaussian.norm
  have e1 := ofReal_integral_eq_lintegral_ofReal (hint.integrableOn (s := T))
    (ae_of_all _ fun x ↦ norm_nonneg x)
  have e2 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ norm_nonneg x)
  have e3 : ENNReal.ofReal (∫ x in T, ‖x‖ ∂γ) = γ T * ENNReal.ofReal (∫ x, ‖x‖ ∂γ) := by
    rw [e1, e2, key]
  have e4 := congrArg ENNReal.toReal e3
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg hT fun x _ ↦ norm_nonneg x), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg x)] at e4
  rw [measureReal_def]
  exact e4

theorem isCone_setOf_mul_norm_le_inner (e : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | s * ‖x‖ ≤ ⟪e, x⟫}, ∀ c : ℝ, 0 < c →
      c • x ∈ {x : EuclideanSpace ℝ (Fin n) | s * ‖x‖ ≤ ⟪e, x⟫} := by
  intro x hx c hc
  simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc, inner_smul_right] at hx ⊢
  nlinarith

theorem measurableSet_setOf_mul_norm_le_inner (e : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | s * ‖x‖ ≤ ⟪e, x⟫} :=
  measurableSet_le (continuous_const.mul continuous_norm).measurable
    (continuous_const.inner continuous_id).measurable

theorem setIntegral_inner_le_of_cone (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hc : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S)
    (e : EuclideanSpace ℝ (Fin n)) {s : ℝ}
    (hm : (stdGaussian (EuclideanSpace ℝ (Fin n))).real S =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | s * ‖x‖ ≤ ⟪e, x⟫}) :
    ∫ x in S, ⟪e, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x in {x | s * ‖x‖ ≤ ⟪e, x⟫}, ⟪e, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set C := {x : EuclideanSpace ℝ (Fin n) | s * ‖x‖ ≤ ⟪e, x⟫} with hCdef
  have hC := measurableSet_setOf_mul_norm_le_inner e s
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪e, x⟫) γ :=
    integrable_inner_stdGaussian e
  have hn' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) γ :=
    integrable_id_stdGaussian.norm
  have hle : ∫ x, (S.indicator (fun x ↦ ⟪e, x⟫) x - C.indicator (fun x ↦ ⟪e, x⟫) x) ∂γ ≤
      ∫ x, s * (S.indicator (fun x ↦ ‖x‖) x - C.indicator (fun x ↦ ‖x‖) x) ∂γ := by
    refine integral_mono ((hi.indicator hS).sub (hi.indicator hC))
      (((hn'.indicator hS).sub (hn'.indicator hC)).const_mul s) fun x ↦ ?_
    by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxS, indicator_of_mem hxC, indicator_of_mem hxS,
        indicator_of_mem hxC]
      simp
    · rw [indicator_of_mem hxS, indicator_of_notMem hxC, indicator_of_mem hxS,
        indicator_of_notMem hxC]
      have : ¬ s * ‖x‖ ≤ ⟪e, x⟫ := hxC
      linarith
    · rw [indicator_of_notMem hxS, indicator_of_mem hxC, indicator_of_notMem hxS,
        indicator_of_mem hxC]
      have : s * ‖x‖ ≤ ⟪e, x⟫ := hxC
      linarith
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxC, indicator_of_notMem hxS,
        indicator_of_notMem hxC]
      simp
  rw [integral_sub (hi.indicator hS) (hi.indicator hC), integral_const_mul,
    integral_sub (hn'.indicator hS) (hn'.indicator hC), integral_indicator hS,
    integral_indicator hC, integral_indicator hS, integral_indicator hC,
    setIntegral_norm_of_cone hn hS hc,
    setIntegral_norm_of_cone hn hC (isCone_setOf_mul_norm_le_inner e s), hm] at hle
  linarith

end B0172
