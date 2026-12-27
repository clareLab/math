module

public import B0172.Gaussian.Density
public import B0172.Gaussian.Subspace

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem lintegral_euclideanSpace_two_le (F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    ∫⁻ x, F x ≤ ∫⁻ s₀, ∫⁻ s₁, F (WithLp.toLp 2 ![s₀, s₁]) := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  rw [← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) F]
  have h3 := (volume_preserving_finTwoArrow ℝ).symm
  rw [← h3.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (le_of_eq ?_)
  congr 1

theorem stdGaussian_two_le_volume {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) S ≤ ENNReal.ofReal (2 * π)⁻¹ * volume S := by
  rw [stdGaussian_eq_withDensity, withDensity_apply _ hS, ← setLIntegral_const]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  unfold gaussianDensity
  have h2 : (√(2 * π)) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  rw [h2]
  have : exp (-‖x‖ ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖])
  have hp : 0 < (2 * π)⁻¹ := by positivity
  nlinarith

theorem measurableSet_parallelogram (α c β v : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | |α * y 0| ≤ v ∧ |c * y 0 + β * y 1| ≤ v} :=
  (measurableSet_le (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ |α * y 0|) (g := fun _ ↦ v)
    (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ |c * y 0 + β * y 1|)
      (g := fun _ ↦ v) (by fun_prop) (by fun_prop))

theorem volume_parallelogram_le {α β c v : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    volume {y : EuclideanSpace ℝ (Fin 2) | |α * y 0| ≤ v ∧ |c * y 0 + β * y 1| ≤ v} ≤
      ENNReal.ofReal (2 * v / α) * ENNReal.ofReal (2 * v / β) := by
  rw [← lintegral_indicator_one (measurableSet_parallelogram α c β v)]
  refine (lintegral_euclideanSpace_two_le _).trans ?_
  have hin : ∀ s₀ : ℝ, ∫⁻ s₁, ({y : EuclideanSpace ℝ (Fin 2) | |α * y 0| ≤ v ∧
      |c * y 0 + β * y 1| ≤ v}.indicator 1 (WithLp.toLp 2 ![s₀, s₁]) : ℝ≥0∞) ≤
      (Icc (-v / α) (v / α)).indicator (fun _ ↦ ENNReal.ofReal (2 * v / β)) s₀ := by
    intro s₀
    by_cases h0 : |α * s₀| ≤ v
    · have hs : s₀ ∈ Icc (-v / α) (v / α) := by
        rw [abs_le] at h0
        constructor
        · rw [div_le_iff₀ hα]; linarith
        · rw [le_div_iff₀ hα]; linarith
      rw [indicator_of_mem hs]
      calc ∫⁻ s₁, ({y : EuclideanSpace ℝ (Fin 2) | |α * y 0| ≤ v ∧
            |c * y 0 + β * y 1| ≤ v}.indicator 1 (WithLp.toLp 2 ![s₀, s₁]) : ℝ≥0∞)
          ≤ ∫⁻ s₁, (Icc ((-v - c * s₀) / β) ((v - c * s₀) / β)).indicator 1 s₁ := by
            refine lintegral_mono fun s₁ ↦ ?_
            by_cases h1 : |c * s₀ + β * s₁| ≤ v
            · have hs1 : s₁ ∈ Icc ((-v - c * s₀) / β) ((v - c * s₀) / β) := by
                rw [abs_le] at h1
                constructor
                · rw [div_le_iff₀ hβ]; linarith
                · rw [le_div_iff₀ hβ]; linarith
              rw [indicator_of_mem hs1]
              exact indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
            · rw [indicator_of_notMem]
              · positivity
              · simp [h1]
        _ = ENNReal.ofReal (2 * v / β) := by
            rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
            congr 1
            field_simp
            ring
    · have : ∀ s₁, ({y : EuclideanSpace ℝ (Fin 2) | |α * y 0| ≤ v ∧
          |c * y 0 + β * y 1| ≤ v}.indicator 1 (WithLp.toLp 2 ![s₀, s₁]) : ℝ≥0∞) = 0 :=
        fun s₁ ↦ indicator_of_notMem (by rintro ⟨h, -⟩; exact h0 h) _
      simp only [this, lintegral_const, zero_mul]
      positivity
  refine (lintegral_mono hin).trans (le_of_eq ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
  congr 1
  congr 1
  field_simp
  ring

theorem map_stdGaussian_orthonormal_two {e f : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, f] i))) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  refine map_stdGaussian_of_inner_eq _ (fun t ↦ t 0 • e + t 1 • f) (fun x t ↦ ?_)
    (fun t ↦ ?_)
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [PiLp.inner_apply (ι := Fin 2), Fin.sum_univ_two]
    simp [real_inner_comm]
  · have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
    have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
    have h : ‖t 0 • e + t 1 • f‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hee, hff, hef, hfe]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem measureReal_inner_sq_add_inner_sq_le {a b : EuclideanSpace ℝ (Fin n)}
    (hD : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) {v : ℝ} (hv : 0 ≤ v) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 ≤ v ^ 2} ≤
      2 * v ^ 2 / (π * √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2)) := by
  have ha : 0 < ‖a‖ := by
    by_contra h
    have h0 : ‖a‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg a)
    rw [h0] at hD
    nlinarith [sq_nonneg ⟪a, b⟫]
  obtain ⟨e, he_def⟩ : ∃ e : EuclideanSpace ℝ (Fin n), e = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hae : a = ‖a‖ • e := by rw [he_def, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  obtain ⟨b', hb'_def⟩ : ∃ b' : EuclideanSpace ℝ (Fin n), b' = b - ⟪e, b⟫ • e := ⟨_, rfl⟩
  have heb' : ⟪e, b'⟫ = 0 := by
    rw [hb'_def, inner_sub_right, real_inner_smul_right, hee, mul_one, sub_self]
  have h1 : ‖b'‖ ^ 2 = ‖b‖ ^ 2 - ⟪e, b⟫ ^ 2 := by
    rw [hb'_def, norm_sub_sq_real, norm_smul, mul_pow, he, real_inner_smul_right,
      Real.norm_eq_abs, sq_abs, real_inner_comm b e]
    ring
  have h2 : ⟪e, b⟫ * ‖a‖ = ⟪a, b⟫ := by
    conv_rhs => rw [hae]
    rw [real_inner_smul_left]
    ring
  have hb'2 : ‖b'‖ ^ 2 * ‖a‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
    rw [h1, ← h2]
    ring
  have hβ : 0 < ‖b'‖ := by
    by_contra h
    have h0 : ‖b'‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg b')
    rw [h0] at hb'2
    linarith
  obtain ⟨f, hf_def⟩ : ∃ f : EuclideanSpace ℝ (Fin n), f = ‖b'‖⁻¹ • b' := ⟨_, rfl⟩
  have hf : ‖f‖ = 1 := by rw [hf_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hβ.ne']
  have hef : ⟪e, f⟫ = 0 := by rw [hf_def, real_inner_smul_right, heb', mul_zero]
  have hb : b = ⟪e, b⟫ • e + ‖b'‖ • f := by
    rw [hf_def, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, hb'_def]
    abel
  have hbx : ∀ x, ⟪b, x⟫ = ⟪e, b⟫ * ⟪e, x⟫ + ‖b'‖ * ⟪f, x⟫ := fun x ↦ by
    conv_lhs => rw [hb]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hax : ∀ x, ⟪a, x⟫ = ‖a‖ * ⟪e, x⟫ := fun x ↦ by
    conv_lhs => rw [hae]
    rw [real_inner_smul_left]
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, f] i))
  have hP0 : ∀ x, P x 0 = ⟪e, x⟫ := fun x ↦ rfl
  have hP1 : ∀ x, P x 1 = ⟪f, x⟫ := fun x ↦ rfl
  have hT := measurableSet_parallelogram (‖a‖) (⟪e, b⟫) (‖b'‖) v
  have hsub : {x | ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 ≤ v ^ 2} ⊆ P ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | |‖a‖ * y 0| ≤ v ∧ |⟪e, b⟫ * y 0 + ‖b'‖ * y 1| ≤ v} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    simp only [mem_preimage, mem_ofPred_eq, hP0, hP1, ← hax, ← hbx]
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ⟪b, x⟫]) hv |> abs_le.2,
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ⟪a, x⟫]) hv |> abs_le.2⟩
  have hmap := map_stdGaussian_orthonormal_two he hf hef
  have hsD : √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) = ‖a‖ * ‖b'‖ := by
    rw [← hb'2, ← mul_pow, Real.sqrt_sq (by positivity), mul_comm]
  have hle : stdGaussian (EuclideanSpace ℝ (Fin n)) (P ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | |‖a‖ * y 0| ≤ v ∧ |⟪e, b⟫ * y 0 + ‖b'‖ * y 1| ≤ v}) ≤
      ENNReal.ofReal (2 * v ^ 2 / (π * √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2))) := by
    rw [← Measure.map_apply P.continuous.measurable hT, hmap]
    refine (stdGaussian_two_le_volume hT).trans ?_
    refine (mul_le_mul' le_rfl (volume_parallelogram_le ha hβ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hsD]
    field_simp
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hle)

end B0172
