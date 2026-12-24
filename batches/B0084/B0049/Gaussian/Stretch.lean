module

public import B0049.Gaussian.Split
public import B0049.OneDim.Phi

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

theorem integral_comp_mul_gaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) {s : ℝ} (hs : 0 < s) :
    ∫ t, exp (-(s ^ 2 - 1) * t ^ 2 / 2) • f (s * t) ∂gaussianReal 0 1 =
      s⁻¹ • ∫ r, f r ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq, integral_gaussianReal_eq]
  have h := Measure.integral_comp_mul_left (fun r ↦ phi r • f r) s
  rw [abs_of_pos (inv_pos.2 hs)] at h
  rw [← h]
  congr 1
  ext t
  rw [smul_smul]
  congr 1
  simp only [phi]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
theorem integrable_mul_of_abs_le_one {ρ f : V → ℝ} (hρ : Measurable ρ) (hf : Measurable f)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hf1 : ∀ x, |f x| ≤ 1) :
    Integrable (fun x ↦ ρ x * f x) (stdGaussian V) := by
  refine Integrable.of_bound (hρ.mul hf).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 x)]
  nlinarith [abs_nonneg (f x), hρ0 x, hρ1 x, hf1 x]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
theorem abs_indicator_one_le (A : Set V) (x : V) : |A.indicator (1 : V → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

omit [BorelSpace V] in
theorem integral_smul_comp_of_indicator {T : V → V} (hT : Measurable T) {ρ : V → ℝ}
    (hρ : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hset : ∀ A : Set V, MeasurableSet A →
      ∫ x, ρ x * A.indicator 1 (T x) ∂stdGaussian V = c * (stdGaussian V A).toReal)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} (hg : StronglyMeasurable g) :
    ∫ x, ρ x • g (T x) ∂stdGaussian V = c • ∫ y, g y ∂stdGaussian V := by
  have hmeas : ((stdGaussian V).withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map T =
      ENNReal.ofReal c • stdGaussian V := by
    ext A hA
    have hpre : MeasurableSet (T ⁻¹' A) := hA.preimage hT
    rw [Measure.map_apply hT hA, withDensity_apply _ hpre, smul_apply, smul_eq_mul,
      ← lintegral_indicator hpre]
    have hint : Integrable (fun x ↦ ρ x * A.indicator (1 : V → ℝ) (T x)) (stdGaussian V) :=
      integrable_mul_of_abs_le_one hρ ((measurable_one.indicator hA).comp hT) hρ0 hρ1
        fun x ↦ abs_indicator_one_le A (T x)
    have h1 : ∫⁻ x, (T ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (ρ x)) x ∂stdGaussian V =
        ENNReal.ofReal (∫ x, ρ x * A.indicator 1 (T x) ∂stdGaussian V) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ mul_nonneg (hρ0 x)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      refine lintegral_congr fun x ↦ ?_
      by_cases h : T x ∈ A
      · simp [indicator, h]
      · simp [indicator, h]
    rw [h1, hset A hA, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := congrArg (fun μ ↦ ∫ y, g y ∂μ) hmeas
  rw [integral_map hT.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_smul_measure] at h
  simp only [ENNReal.toReal_ofReal (hρ0 _), ENNReal.toReal_ofReal hc] at h
  exact h

noncomputable def stretchScale (a : V) : ℝ := (√(1 + ‖a‖ ^ 2) - 1) / ‖a‖ ^ 2

noncomputable def stretchMap (a : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + stretchScale a • (innerSL ℝ a).smulRight a

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stretchMap_apply (a x : V) : stretchMap a x = x + (stretchScale a * ⟪a, x⟫) • a := by
  simp [stretchMap, mul_smul]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stretchScale_mul {a : V} (ha : a ≠ 0) : 1 + stretchScale a * ‖a‖ ^ 2 = √(1 + ‖a‖ ^ 2) := by
  have : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  rw [stretchScale, div_mul_cancel₀ _ this]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem inner_stretchMap (a x y : V) : ⟪stretchMap a x, y⟫ = ⟪x, stretchMap a y⟫ := by
  rw [stretchMap_apply, stretchMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a x]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stretchMap_self (a : V) : stretchMap a a = √(1 + ‖a‖ ^ 2) • a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [stretchMap_apply]
  rw [stretchMap_apply, real_inner_self_eq_norm_sq, ← stretchScale_mul ha, add_smul, one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stretchMap_split {a : V} (ha : a ≠ 0) (t : ℝ) (w : V) (hw : ⟪a, w⟫ = 0) :
    stretchMap a (t • (‖a‖⁻¹ • a) + w) = (√(1 + ‖a‖ ^ 2) * t) • (‖a‖⁻¹ • a) + w := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  set e := ‖a‖⁻¹ • a with he
  have hin : ⟪a, t • e + w⟫ = t * ‖a‖ := by
    rw [inner_add_right, hw, add_zero, he, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hc : (stretchScale a * (t * ‖a‖)) • a = (stretchScale a * ‖a‖ ^ 2 * t) • e := by
    rw [he, smul_smul]
    congr 1
    field_simp
  rw [stretchMap_apply, hin, hc, ← stretchScale_mul ha, add_mul, one_mul, add_smul]
  abel

theorem integral_indicator_stretch (a : V) {A : Set V} (hA : MeasurableSet A) :
    ∫ x, exp (-⟪a, x⟫ ^ 2 / 2) * A.indicator 1 (stretchMap a x) ∂stdGaussian V =
      (√(1 + ‖a‖ ^ 2))⁻¹ * (stdGaussian V A).toReal := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [stretchMap_apply, integral_indicator_one hA, measureReal_def]
  set s := √(1 + ‖a‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 - 1 = ‖a‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  set e := ‖a‖⁻¹ • a
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  have hint : Integrable (fun x ↦ exp (-⟪a, x⟫ ^ 2 / 2) * A.indicator 1 (stretchMap a x))
      (stdGaussian V) :=
    integrable_mul_of_abs_le_one (by fun_prop)
      ((measurable_one.indicator hA).comp (stretchMap a).continuous.measurable)
      (fun x ↦ (exp_pos _).le) (fun x ↦ exp_le_one_iff.2 (by nlinarith [sq_nonneg ⟪a, x⟫]))
      fun x ↦ abs_indicator_one_le A _
  have hint2 : Integrable (A.indicator (1 : V → ℝ)) (stdGaussian V) :=
    (integrable_const 1).indicator hA
  rw [(integral_split e he hint).1, ← measureReal_def, ← integral_indicator_one hA,
    (integral_split e he hint2).1,
    ← integral_const_mul]
  congr 1
  ext w
  have hw : ⟪a, (w : V)⟫ = 0 := by
    have h0 : ⟪e, (w : V)⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
    rw [real_inner_smul_left] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (inv_ne_zero (norm_ne_zero_iff.2 ha))
    · exact h
  have hinner : ∀ t : ℝ, ⟪a, t • e + (w : V)⟫ = t * ‖a‖ := by
    intro t
    rw [inner_add_right, hw, add_zero, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have h1 := integral_comp_mul_gaussian (fun r ↦ A.indicator (1 : V → ℝ) (r • e + (w : V))) hs
  simp only [smul_eq_mul] at h1
  rw [← h1]
  congr 1
  ext t
  rw [hinner, stretchMap_split ha t w hw, hs2]
  congr 2
  ring

theorem integral_stretch (a : V) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F}
    (hg : StronglyMeasurable g) :
    ∫ x, exp (-⟪a, x⟫ ^ 2 / 2) • g (stretchMap a x) ∂stdGaussian V =
      (√(1 + ‖a‖ ^ 2))⁻¹ • ∫ y, g y ∂stdGaussian V :=
  integral_smul_comp_of_indicator (stretchMap a).continuous.measurable (by fun_prop)
    (fun x ↦ (exp_pos _).le) (fun x ↦ exp_le_one_iff.2 (by nlinarith [sq_nonneg ⟪a, x⟫]))
    (inv_nonneg.2 (Real.sqrt_nonneg _)) (fun A hA ↦ integral_indicator_stretch a hA) hg

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem inner_stretchMap_self (α x : V) : ⟪α, stretchMap α x⟫ = √(1 + ‖α‖ ^ 2) * ⟪α, x⟫ := by
  rw [← inner_stretchMap, stretchMap_self, real_inner_smul_left]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem injective_stretchMap (α : V) : Function.Injective (stretchMap α) := by
  intro x y hxy
  have hσ : 0 < √(1 + ‖α‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h := congrArg (fun z ↦ ⟪α, z⟫) hxy
  simp only [inner_stretchMap_self] at h
  have hα : ⟪α, x⟫ = ⟪α, y⟫ := mul_left_cancel₀ hσ.ne' h
  rw [stretchMap_apply, stretchMap_apply, hα] at hxy
  exact add_right_cancel hxy

omit [MeasurableSpace V] [BorelSpace V] in
noncomputable def stretchEquiv (α : V) : V ≃L[ℝ] V :=
  (LinearEquiv.ofInjectiveEndo (stretchMap α : V →ₗ[ℝ] V)
    (injective_stretchMap α)).toContinuousLinearEquiv

omit [MeasurableSpace V] [BorelSpace V] in
theorem stretchEquiv_apply (α x : V) : stretchEquiv α x = stretchMap α x := rfl

theorem setIntegral_image_stretchEquiv (α : V) {A : Set V} (hA : IsClosed A) {G : V → ℝ}
    (hG : Measurable G) :
    ∫ y in stretchEquiv α '' A, G y ∂stdGaussian V =
      √(1 + ‖α‖ ^ 2) * ∫ x in A, exp (-⟪α, x⟫ ^ 2 / 2) * G (stretchMap α x) ∂stdGaussian V := by
  have hσ : 0 < √(1 + ‖α‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hB : MeasurableSet (stretchEquiv α '' A) :=
    ((stretchEquiv α).toHomeomorph.isClosed_image.2 hA).measurableSet
  have h := integral_stretch α (g := (stretchEquiv α '' A).indicator G)
    (hG.indicator hB).stronglyMeasurable
  have e : ∀ x, (stretchEquiv α '' A).indicator G (stretchMap α x) =
      A.indicator (fun x ↦ G (stretchMap α x)) x := by
    intro x
    by_cases hx : x ∈ A
    · have hm : stretchMap α x ∈ stretchEquiv α '' A := ⟨x, hx, rfl⟩
      rw [indicator_of_mem hm, indicator_of_mem hx]
    · have hm : stretchMap α x ∉ stretchEquiv α '' A := by
        rintro ⟨y, hy, hyx⟩
        exact hx (injective_stretchMap α hyx ▸ hy)
      rw [indicator_of_notMem hm, indicator_of_notMem hx]
  simp only [e, smul_eq_mul] at h
  have h2 : ∫ x in A, exp (-⟪α, x⟫ ^ 2 / 2) * G (stretchMap α x) ∂stdGaussian V =
      ∫ x, exp (-⟪α, x⟫ ^ 2 / 2) * A.indicator (fun x ↦ G (stretchMap α x)) x ∂stdGaussian V := by
    rw [← integral_indicator hA.measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ A
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [← integral_indicator hB, h2, h, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]

end B0049
