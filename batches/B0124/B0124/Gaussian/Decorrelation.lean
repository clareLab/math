module

public import B0124.OrnsteinUhlenbeck.Derivatives
public import B0070.OrnsteinUhlenbeck.Semigroup
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem integral_abs_apply_le_norm (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∫ h, |L h| ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ ‖L‖ := by
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hv : ‖v‖ = ‖L‖ := by simp [v]
  have hL : ∀ h, L h = ⟪v, h⟫ := fun h ↦ (InnerProductSpace.toDual_symm_apply).symm
  simp_rw [hL]
  rw [← hv]
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  set e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have hve : ∀ h, ⟪v, h⟫ = ‖v‖ * ⟪h, e⟫ := by
    intro h
    rw [real_inner_comm, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  simp_rw [hve, abs_mul, abs_of_pos hn]
  rw [integral_const_mul]
  refine mul_le_of_le_one_right hn.le ?_
  have hsq := integrable_inner_sq_stdGaussian e
  calc ∫ h, |⟪h, e⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ h, (⟪h, e⟫ ^ 2 + 1) / 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hsq.add (integrable_const 1)).div_const 2) (ae_of_all _ fun h ↦ ?_)
        show |⟪h, e⟫| ≤ (⟪h, e⟫ ^ 2 + 1) / 2
        nlinarith [sq_abs ⟪h, e⟫, sq_nonneg (|⟪h, e⟫| - 1)]
    _ = 1 := by
        rw [integral_div, integral_inner_sq_add_one he]
        norm_num

theorem measurable_fderiv_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Type*}
    [MeasurableSpace X] {a b : X → EuclideanSpace ℝ (Fin n)} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun x ↦ fderiv ℝ f (a x) (b x) := by
  have hc : Continuous fun q : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) ↦
      q.1 q.2 := continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (((measurable_fderiv ℝ f).comp ha).prodMk hb)

theorem integral_abs_fderiv_rotation {f : EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℝ}
    (hφ : φ ∈ Icc 0 π) :
    ∫ p, |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ p, |fderiv ℝ f p.1 p.2|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hc : cos φ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos φ, cos_le_one φ⟩
  have hs : √(1 - cos φ ^ 2) = sin φ := by
    rw [← sin_sq, Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)]
  have hmap := map_prod_reflection_stdGaussian (n := n) hc
  rw [hs] at hmap
  have hm : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |fderiv ℝ f q.1 q.2| := continuous_abs.measurable.comp
        (measurable_fderiv_apply (f := f) measurable_fst measurable_snd)
  conv_rhs => rw [← hmap]
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  congr 1
  ext p
  have e : -(sin φ) • p.1 + cos φ • p.2 = -(sin φ • p.1 - cos φ • p.2) := by
    rw [neg_sub, neg_smul]
    abel
  rw [e, map_neg, abs_neg]

theorem integral_abs_fderiv_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ : ℝ}
    (hℓ : ∀ x, ‖fderiv ℝ f x‖ ≤ ℓ) :
    ∫ p, |fderiv ℝ f p.1 p.2|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ℓ := by
  have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans (hℓ 0)
  have hn : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := IsGaussian.integrable_id.norm
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |fderiv ℝ f p.1 p.2|)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
    refine ((hn.comp_snd (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).const_mul ℓ).mono'
      (continuous_abs.measurable.comp
        (measurable_fderiv_apply (f := f) measurable_fst measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact ((fderiv ℝ f p.1).le_opNorm p.2).trans (mul_le_mul_of_nonneg_right (hℓ _)
      (norm_nonneg _))
  rw [integral_prod _ hint]
  calc ∫ g, ∫ h, |fderiv ℝ f (g, h).1 (g, h).2| ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ _g, ℓ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun g ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (integrable_const ℓ) (ae_of_all _ fun g ↦ ?_)
        exact (integral_abs_apply_le_norm (fderiv ℝ f g)).trans (hℓ g)
    _ = ℓ := by simp


theorem integral_abs_sub_rotation_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {ℓ : ℝ} (hℓ : ∀ x, ‖fderiv ℝ f x‖ ≤ ℓ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 π) :
    ∫ p, |f (cos θ • p.1 + sin θ • p.2) - f p.1|
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      θ * ℓ := by
  have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans (hℓ 0)
  set μ := (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))
  have hn : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := IsGaussian.integrable_id.norm
  have hB : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1‖ + ‖p.2‖) μ := (hn.comp_fst _).add (hn.comp_snd _)
  have hD : ∀ (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (φ : ℝ),
      HasDerivAt (fun φ ↦ f (cos φ • p.1 + sin φ • p.2))
        (fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)) φ := by
    intro p φ
    have hc : HasDerivAt (fun φ : ℝ ↦ cos φ • p.1 + sin φ • p.2)
        (-(sin φ) • p.1 + cos φ • p.2) φ :=
      ((hasDerivAt_cos φ).smul_const p.1).add ((hasDerivAt_sin φ).smul_const p.2)
    exact (hf _).hasFDerivAt.comp_hasDerivAt φ hc
  have hDb : ∀ (φ : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)| ≤
        ℓ * (‖p.1‖ + ‖p.2‖) := by
    intro φ p
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul (hℓ _) ?_ (norm_nonneg _) hℓ0)
    calc ‖-(sin φ) • p.1 + cos φ • p.2‖ ≤ ‖-(sin φ) • p.1‖ + ‖cos φ • p.2‖ := norm_add_le _ _
      _ = |sin φ| * ‖p.1‖ + |cos φ| * ‖p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
          gcongr
          · exact abs_sin_le_one φ
          · exact abs_cos_le_one φ
      _ = ‖p.1‖ + ‖p.2‖ := by ring
  have hDm : Measurable fun q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      |fderiv ℝ f (cos q.1 • q.2.1 + sin q.1 • q.2.2) (-(sin q.1) • q.2.1 + cos q.1 • q.2.2)| :=
    continuous_abs.measurable.comp (measurable_fderiv_apply (f := f) (by fun_prop) (by fun_prop))
  have hFTC : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      |f (cos θ • p.1 + sin θ • p.2) - f p.1| ≤ ∫ φ in Ioc 0 θ,
        |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)| := by
    intro p
    have hm : Measurable fun φ : ℝ ↦
        fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2) :=
      measurable_fderiv_apply (f := f) (by fun_prop) (by fun_prop)
    have hii : IntervalIntegrable (fun φ : ℝ ↦
        fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)) volume 0 θ :=
      (intervalIntegrable_const (c := ℓ * (‖p.1‖ + ‖p.2‖))).mono_fun' hm.aestronglyMeasurable
        (ae_of_all _ fun φ ↦ by simp only [Real.norm_eq_abs]; exact hDb φ p)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hD p φ) hii
    simp only [cos_zero, sin_zero, one_smul, zero_smul, add_zero] at h
    rw [← h, intervalIntegral.integral_of_le hθ.1]
    exact abs_integral_le_integral_abs
  have hJ : Integrable (Function.uncurry fun (φ : ℝ)
      (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)|)
      ((volume.restrict (Ioc 0 θ)).prod μ) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) θ)) := by
      rw [isFiniteMeasure_restrict]
      exact measure_Ioc_lt_top.ne
    refine ((hB.comp_snd (volume.restrict (Ioc 0 θ))).const_mul ℓ).mono' hDm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_abs]
    exact hDb q.1 q.2
  have hI1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f (cos θ • p.1 + sin θ • p.2) - f p.1|) μ := by
    refine (hB.const_mul (θ * ℓ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (continuous_abs.comp ((hf.continuous.comp (by fun_prop)).sub
        (hf.continuous.comp continuous_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      refine (hFTC p).trans ?_
      calc ∫ φ in Ioc 0 θ, |fderiv ℝ f (cos φ • p.1 + sin φ • p.2)
            (-(sin φ) • p.1 + cos φ • p.2)|
          ≤ ∫ _φ in Ioc 0 θ, ℓ * (‖p.1‖ + ‖p.2‖) := by
            refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc fun φ _ ↦ hDb φ p
            exact (integrableOn_const (C := ℓ * (‖p.1‖ + ‖p.2‖))
              measure_Ioc_lt_top.ne).mono' (hDm.comp (measurable_id.prodMk
                measurable_const)).aestronglyMeasurable (ae_of_all _ fun φ ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hDb φ p)
        _ = θ * ℓ * (‖p.1‖ + ‖p.2‖) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hθ.1, smul_eq_mul]
            ring
  calc ∫ p, |f (cos θ • p.1 + sin θ • p.2) - f p.1| ∂μ
      ≤ ∫ p, (∫ φ in Ioc 0 θ,
          |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)|) ∂μ :=
        integral_mono hI1 hJ.integral_prod_right hFTC
    _ = ∫ φ in Ioc 0 θ, ∫ p,
          |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)| ∂μ :=
        (integral_integral_swap hJ).symm
    _ = ∫ _φ in Ioc 0 θ, ∫ p, |fderiv ℝ f p.1 p.2| ∂μ :=
        setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦
          integral_abs_fderiv_rotation ⟨hφ.1.le, hφ.2.trans hθ.2⟩
    _ = θ * ∫ p, |fderiv ℝ f p.1 p.2| ∂μ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hθ.1, smul_eq_mul, sub_zero]
    _ ≤ θ * ℓ := mul_le_mul_of_nonneg_left (integral_abs_fderiv_le hℓ) hθ.1

end B0124
