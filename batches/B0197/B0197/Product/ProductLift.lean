module

public import B0197.Product.ProductDensity

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem measurable_representationDensity {r : ℝ} {g : Heis k → ℝ}
    (hg : ContDiff ℝ ∞ (coordRep g)) : Measurable (representationDensity r g) := by
  have hΦ : ContDiff ℝ ∞ fun q : CoordinateTriple k × CoordinateSpace k =>
      cutoff k q.2 * coordRep g (coordEquiv k ((coordEquiv k).symm q.1 *
        dilation r (coordinatePoint q.2))) :=
    (contDiff_cutoff.comp contDiff_snd).mul (hg.comp (contDiff_coord_mul.comp
      (contDiff_fst.prodMk ((contDiff_coord_dilation r).comp
        (contDiff_coordinatePoint.comp contDiff_snd)))))
  have hc := continuous_coordinateSecondDeriv_param hΦ
  have e : representationDensity r g = (fun q : CoordinateTriple k × CoordinateSpace k =>
      coordinateSecondDeriv (fun w => cutoff k w * coordRep g (coordEquiv k
        ((coordEquiv k).symm q.1 * dilation r (coordinatePoint w)))) q.2) ∘
      fun p : Heis k × CoordinateSpace k => (coordEquiv k p.1, p.2) := rfl
  rw [e]
  exact hc.measurable.comp ((coordMeasurableEquiv k).measurable.prodMap measurable_id)

theorem norm_toLp_sq_auxiliary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Heis k × CoordinateSpace k → E} (hB : MemLp B 2 (auxiliaryMeasure k)) :
    ‖hB.toLp B‖ ^ 2 = ∫ p, ‖B p‖ ^ 2 ∂auxiliaryMeasure k := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hB.coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq]

theorem exists_product_lift (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k)))
      (g : Fin m → Heis k → ℝ) (B : ℝ), 0 ≤ B →
      (∀ t, ContDiff ℝ ∞ (coordRep (g t))) →
      (∀ t ζ, ContDiff ℝ ∞ fun w => g t (rescaledPoint (scale j) ζ w)) →
      (∀ t ζ (w : CoordinateSpace k), ‖w‖ ≤ 1 → ∀ i ≤ derivOrder k,
        ‖iteratedFDeriv ℝ i (fun w => g t (rescaledPoint (scale j) ζ w)) w‖ ≤ B) →
      ∀ v : HorizontalSpace k, ∃ a : AuxiliarySpace k,
        (∀ x, (auxiliaryField hk j).synthesis hk a x =
          (layerComponent j p b x * ∏ t, g t x) • v) ∧ ‖a‖ ≤ K * B ^ m * ‖b‖ * ‖v‖ := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨K₁, hK₁0, hK₁⟩ := abs_representationDensity_le hk p m
  have hL := measurableSet_layerSupport hk
  have hLf : volume (layerSupport k) ≠ ⊤ := (isCompact_layerSupport hk).measure_lt_top.ne
  set V := volume.real (layerSupport k)
  set Vc := volume.real (Metric.closedBall (0 : CoordinateSpace k) 1)
  set mass := auxiliaryMass k
  set Iψ := ∫ u, bump k u ^ 2
  have hmass := auxiliaryMass_pos hk
  have hIψ : 0 < Iψ := integral_bump_sq_pos
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hI0 : Iψ ≠ 0 := hIψ.ne'
  refine ⟨‖dualFrame hk‖ * (√mass / Iψ) * (K₁ * V * √Vc), by positivity,
    fun j b g B hB0 hgc hgs hgB v => ?_⟩
  have hs := scale_pos j
  set r := scale j with hr
  set T : Heis k → ℝ := fun x => layerComponent j p b x * ∏ t, g t x with hT
  have hTc : ContDiff ℝ ∞ (coordRep T) :=
    (contDiff_coordRep_layerComponent hk j p b).mul (contDiff_prod fun t _ => hgc t)
  have hTs : ∀ z, ContDiff ℝ ∞ fun w => T (rescaledPoint r z w) := fun z =>
    (contDiff_layerComponent_rescaled hk j p b r z).mul (contDiff_prod fun t _ => hgs t z)
  set G : Heis k → ℝ := fun z => r⁻¹ ^ (k + 1) *
    ∫ u, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart r z u) * |b u| with hG
  have hGi : Integrable fun z => G z ^ 2 := by
    have h := (integrable_sq_integral_indicator_chart hs hL hLf b).const_mul ((r⁻¹ ^ (k + 1)) ^ 2)
    refine h.congr (ae_of_all _ fun z => ?_)
    simp only [hG]
    ring
  have hGint : ∫ z, G z ^ 2 ≤ r⁻¹ ^ (2 * k + 2) * ((r ^ (2 * k + 2) * V) ^ 2 * ‖b‖ ^ 2) := by
    have h := integral_sq_integral_indicator_chart_le hs hL hLf b
    have e : ∫ z, G z ^ 2 = r⁻¹ ^ (2 * k + 2) * ∫ z, (∫ u, (layerSupport k).indicator
        (fun _ => (1 : ℝ)) (chart r z u) * |b u|) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hG]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hDm := measurable_representationDensity (r := r) hTc
  have hDb : ∀ q : Heis k × CoordinateSpace k,
      |representationDensity r T q| ≤ K₁ * B ^ m * G q.1 := fun q =>
    hK₁ j b g B hB0 hgs hgB q.1 q.2
  have hcube : volume (Metric.closedBall (0 : CoordinateSpace k) 1) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hdom : Integrable (fun q : Heis k × CoordinateSpace k => (K₁ * B ^ m) ^ 2 * G q.1 ^ 2 * 1)
      (auxiliaryMeasure k) :=
    (hGi.const_mul ((K₁ * B ^ m) ^ 2)).mul_prod (integrableOn_const hcube)
  have hD2 : Integrable (fun q => ‖representationDensity r T q‖ ^ 2) (auxiliaryMeasure k) := by
    refine Integrable.mono' hdom (hDm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, mul_one]
    have h1 := hDb q
    have h2 : 0 ≤ K₁ * B ^ m * G q.1 := (abs_nonneg _).trans h1
    calc |representationDensity r T q| ^ 2 ≤ (K₁ * B ^ m * G q.1) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (K₁ * B ^ m) ^ 2 * G q.1 ^ 2 := by ring
  have hDmem : MemLp (representationDensity r T) 2 (auxiliaryMeasure k) :=
    (memLp_two_iff_integrable_sq_norm hDm.aestronglyMeasurable).2 hD2
  have hDint : ∫ q, ‖representationDensity r T q‖ ^ 2 ∂auxiliaryMeasure k ≤
      (K₁ * B ^ m) ^ 2 * (r⁻¹ ^ (2 * k + 2) * ((r ^ (2 * k + 2) * V) ^ 2 * ‖b‖ ^ 2)) * Vc := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun q => sq_nonneg _) hdom
      (ae_of_all _ fun q => ?_)).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, mul_one]
      have h1 := hDb q
      calc |representationDensity r T q| ^ 2 ≤ (K₁ * B ^ m * G q.1) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (K₁ * B ^ m) ^ 2 * G q.1 ^ 2 := by ring
    · rw [auxiliaryMeasure, integral_prod_mul (fun z => (K₁ * B ^ m) ^ 2 * G z ^ 2)
        (fun _ => (1 : ℝ)), integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGint (sq_nonneg _))
        measureReal_nonneg
  set κ := r⁻¹ ^ (k + 1) * √mass / Iψ with hκ
  have hBv : MemLp (fun q => (κ * representationDensity r T q) • v) 2 (auxiliaryMeasure k) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hDm.const_mul κ).aestronglyMeasurable.smul_const v)).2 ?_
    refine (hD2.const_mul (κ ^ 2 * ‖v‖ ^ 2)).congr (ae_of_all _ fun q => ?_)
    simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_mul, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  refine ⟨auxiliaryLift hk hBv, fun x => ?_, ?_⟩
  · rw [synthesis_auxiliaryLift hk j hBv x]
    have hint := integrable_smul_of_memLp (memLp_auxiliaryWeight hk j x) hDmem
    simp_rw [smul_smul]
    rw [integral_smul_const]
    congr 1
    have e1 : ∫ q, auxiliaryWeight j x q * (κ * representationDensity r T q) ∂auxiliaryMeasure k =
        κ * ∫ q, auxiliaryWeight j x q * representationDensity r T q ∂auxiliaryMeasure k := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      ring
    rw [e1, integral_auxiliaryWeight_mul_density hk j hTs hDmem x, hκ]
    simp only [hT]
    have hr0 : r ≠ 0 := hs.ne'
    have hm0 : √mass ≠ 0 := (Real.sqrt_pos.2 hmass).ne'
    rw [show r⁻¹ ^ (k + 1) * √mass / Iψ * (r ^ (k + 1) * Iψ / √mass *
        (layerComponent j p b x * ∏ t, g t x)) = (r⁻¹ ^ (k + 1) * r ^ (k + 1)) * (√mass / √mass) *
        (Iψ / Iψ) * (layerComponent j p b x * ∏ t, g t x) by ring, ← mul_pow,
      inv_mul_cancel₀ hr0, one_pow, div_self hm0, div_self hI0, one_mul, one_mul, one_mul]
  · refine (norm_auxiliaryLift_le hk hBv).trans ?_
    have hn := norm_toLp_sq_auxiliary hBv
    have hnorm : ∫ q, ‖(κ * representationDensity r T q) • v‖ ^ 2 ∂auxiliaryMeasure k =
        κ ^ 2 * ‖v‖ ^ 2 * ∫ q, ‖representationDensity r T q‖ ^ 2 ∂auxiliaryMeasure k := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [norm_smul, Real.norm_eq_abs]
      rw [abs_mul, mul_pow, mul_pow, sq_abs]
      ring
    have hκ2 : κ ^ 2 * (r⁻¹ ^ (2 * k + 2) * (r ^ (2 * k + 2)) ^ 2) = (√mass / Iψ) ^ 2 := by
      have hr0 : r ≠ 0 := hs.ne'
      have e1 : r⁻¹ ^ (2 * k + 2) * r ^ (2 * k + 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
      calc κ ^ 2 * (r⁻¹ ^ (2 * k + 2) * (r ^ (2 * k + 2)) ^ 2) =
            (√mass / Iψ) ^ 2 * (r⁻¹ ^ (2 * k + 2) * r ^ (2 * k + 2)) ^ 2 := by rw [hκ]; ring
        _ = (√mass / Iψ) ^ 2 := by rw [e1, one_pow, mul_one]
    have hle : ‖hBv.toLp _‖ ^ 2 ≤ ((√mass / Iψ) * (K₁ * V * √Vc) * B ^ m * ‖b‖ * ‖v‖) ^ 2 := by
      rw [hn, hnorm]
      calc κ ^ 2 * ‖v‖ ^ 2 * ∫ q, ‖representationDensity r T q‖ ^ 2 ∂auxiliaryMeasure k ≤
            κ ^ 2 * ‖v‖ ^ 2 * ((K₁ * B ^ m) ^ 2 *
              (r⁻¹ ^ (2 * k + 2) * ((r ^ (2 * k + 2) * V) ^ 2 * ‖b‖ ^ 2)) * Vc) :=
            mul_le_mul_of_nonneg_left hDint (by positivity)
        _ = (κ ^ 2 * (r⁻¹ ^ (2 * k + 2) * (r ^ (2 * k + 2)) ^ 2)) *
              (‖v‖ ^ 2 * (K₁ * B ^ m) ^ 2 * V ^ 2 * ‖b‖ ^ 2 * Vc) := by ring
        _ = ((√mass / Iψ) * (K₁ * V * √Vc) * B ^ m * ‖b‖ * ‖v‖) ^ 2 := by
            rw [hκ2, show ((√mass / Iψ) * (K₁ * V * √Vc) * B ^ m * ‖b‖ * ‖v‖) ^ 2 =
              (√mass / Iψ) ^ 2 * (‖v‖ ^ 2 * (K₁ * B ^ m) ^ 2 * V ^ 2 * ‖b‖ ^ 2 * √Vc ^ 2) by
                ring, Real.sq_sqrt measureReal_nonneg]
    have hle' := abs_le_of_sq_le_sq' hle (by have := hK₁0; positivity)
    calc ‖dualFrame hk‖ * ‖hBv.toLp _‖ ≤
          ‖dualFrame hk‖ * ((√mass / Iψ) * (K₁ * V * √Vc) * B ^ m * ‖b‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hle'.2 (norm_nonneg _)
      _ = ‖dualFrame hk‖ * (√mass / Iψ) * (K₁ * V * √Vc) * B ^ m * ‖b‖ * ‖v‖ := by ring

end

end B0197
