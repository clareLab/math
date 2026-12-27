module

public import B0142.GaussianRotation.Affine
public import B0142.Model.LogConvex

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

noncomputable def posteriorDensity (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  likelihoodRatio (X ω) y / marginalDensity P X y

noncomputable def posteriorMean (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (w : Ω → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  likelihood P X w y / marginalDensity P X y

theorem posteriorDensity_pos (hX : Measurable X) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    0 < posteriorDensity P X ω y :=
  div_pos (likelihoodRatio_pos _ _) (marginalDensity_pos (P := P) hX y)

theorem measurable_posteriorDensity (hX : Measurable X) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ posteriorDensity P X p.2 p.1 :=
  (measurable_likelihoodRatio.comp ((hX.comp measurable_snd).prodMk measurable_fst)).div
    ((measurable_marginalDensity hX).comp measurable_fst)

theorem integral_posteriorDensity (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, posteriorDensity P X ω y ∂P = 1 := by
  unfold posteriorDensity
  rw [integral_div]
  exact div_self (marginalDensity_pos (P := P) hX y).ne'

theorem integrable_posteriorDensity (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ posteriorDensity P X ω y) P :=
  (integrable_likelihoodRatio_comp hX y).div_const _

omit [IsProbabilityMeasure P] in
theorem posteriorMean_eq_integral(w : Ω → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean P X w y = ∫ ω, w ω * posteriorDensity P X ω y ∂P := by
  unfold posteriorMean likelihood posteriorDensity
  rw [← integral_div]
  simp_rw [mul_div_assoc]

theorem measurable_posteriorMean (hX : Measurable X) {w : Ω → ℝ} (hw : Measurable w) :
    Measurable (posteriorMean P X w) :=
  (measurable_likelihood hX hw).div (measurable_marginalDensity hX)

theorem abs_posteriorMean_le (hX : Measurable X) {w : Ω → ℝ} (hw1 : ∀ ω, |w ω| ≤ 1)
    (y : EuclideanSpace ℝ (Fin d)) : |posteriorMean P X w y| ≤ 1 := by
  unfold posteriorMean
  have hS := marginalDensity_pos (P := P) hX y
  rw [abs_div, abs_of_pos hS, div_le_one hS]
  simpa using abs_likelihood_le hX hw1 y

theorem posteriorMean_one (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean P X (fun _ ↦ 1) y = 1 := by
  rw [posteriorMean_eq_integral]
  simp_rw [one_mul]
  exact integral_posteriorDensity hX y

theorem affineProjection_const (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    affineProjection (fun _ ↦ c) y = c := by
  unfold affineProjection
  rw [integral_const, probReal_univ, one_smul, integral_smul, integral_id_stdGaussian, smul_zero,
    inner_zero_left, add_zero]

theorem measurable_affineProjection (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (affineProjection f) := by
  unfold affineProjection
  exact measurable_const.add (continuous_const.inner continuous_id).measurable

theorem abs_sub_affineProjection_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hf1 : ∀ y, |f y| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    |f y - affineProjection f y| ≤ 2 + ‖y‖ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have h1 : |∫ x, f x ∂γ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := γ) (C := 1) (f := f)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf1 x)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hf2 : ∫ x, f x ^ 2 ∂γ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := γ) (C := 1) (f := fun x ↦ f x ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf1 x))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have h2 : ‖∫ x, f x • x ∂γ‖ ≤ 1 := by
    have hs := norm_sq_integral_smul_le hf hf1
    nlinarith [norm_nonneg (∫ x, f x • x ∂γ)]
  have h3 : |⟪∫ x, f x • x ∂γ, y⟫| ≤ ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg y])
  unfold affineProjection
  calc |f y - (∫ x, f x ∂γ + ⟪∫ x, f x • x ∂γ, y⟫)|
      ≤ |f y| + |∫ x, f x ∂γ + ⟪∫ x, f x • x ∂γ, y⟫| := abs_sub _ _
    _ ≤ |f y| + (|∫ x, f x ∂γ| + |⟪∫ x, f x • x ∂γ, y⟫|) := by
        gcongr
        exact abs_add_le _ _
    _ ≤ 1 + (1 + ‖y‖) := by
        gcongr
        exact hf1 y
    _ = 2 + ‖y‖ := by ring

theorem integrable_two_add_norm_sq :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 + ‖y‖) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hn : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm.integrable_sq
  have hn1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm
  refine (((integrable_const (4 : ℝ)).add (hn1.const_mul 4)).add hn).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply]
  ring

theorem integrable_sq_sub_affineProjection {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
    Integrable (fun y ↦ (f y - affineProjection f y) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine integrable_two_add_norm_sq.mono' ((hf.sub (measurable_affineProjection f)).pow_const
    2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_affineProjection_le hf hf1 y) 2

theorem integrable_mul_posteriorDensity (hX : Measurable X) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgm : Measurable g) (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ g p.1 * posteriorDensity P X p.2 p.1)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      g p.1 * posteriorDensity P X p.2 p.1 :=
    (hgm.comp measurable_fst).mul (measurable_posteriorDensity hX)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · show Integrable (fun ω ↦ g y * posteriorDensity P X ω y) P
    exact (integrable_posteriorDensity hX y).const_mul _
  refine hg.norm.congr (ae_of_all _ fun y ↦ ?_)
  have e : ∀ ω, ‖g y * posteriorDensity P X ω y‖ = ‖g y‖ * posteriorDensity P X ω y :=
    fun ω ↦ by rw [norm_mul, Real.norm_of_nonneg (posteriorDensity_pos hX ω y).le]
  show ‖g y‖ = ∫ ω, ‖g y * posteriorDensity P X ω y‖ ∂P
  simp_rw [e]
  rw [integral_const_mul, integral_posteriorDensity hX y, mul_one]

theorem posteriorMean_sub_affineProjection (hX : Measurable X) {w : Ω → ℝ} (hw : Measurable w)
    (hw1 : ∀ ω, |w ω| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean P X w y - affineProjection (posteriorMean P X w) y =
      ∫ ω, w ω * (posteriorDensity P X ω y -
        ∫ x, posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) -
        ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hr := measurable_posteriorDensity (P := P) hX
  have hr0 : ∀ ω x, 0 ≤ posteriorDensity P X ω x := fun ω x ↦ (posteriorDensity_pos hX ω x).le
  have hfm : Measurable (posteriorMean P X w) := measurable_posteriorMean hX hw
  have hf1 : ∀ x, |posteriorMean P X w x| ≤ 1 := abs_posteriorMean_le hX hw1
  have hI1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      1 * posteriorDensity P X p.2 p.1) (γ.prod P) :=
    integrable_mul_posteriorDensity hX measurable_const (integrable_const 1)
  have hIy : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ⟪y, p.1⟫ * posteriorDensity P X p.2 p.1) (γ.prod P) :=
    integrable_mul_posteriorDensity hX (continuous_const.inner continuous_id).measurable
      (integrable_inner_stdGaussian y)
  have hW1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      w p.2 * posteriorDensity P X p.2 p.1) (γ.prod P) := by
    refine hI1.mono' ((hw.comp measurable_snd).mul hr).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr0 _ _)]
    exact mul_le_mul_of_nonneg_right (hw1 _) (hr0 _ _)
  have hWy : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ⟪y, p.1⟫ * (w p.2 * posteriorDensity P X p.2 p.1)) (γ.prod P) := by
    refine hIy.norm.mono' (((continuous_const.inner continuous_id).measurable.comp
      measurable_fst).mul ((hw.comp measurable_snd).mul hr)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    simp only [norm_mul]
    rw [Real.norm_of_nonneg (hr0 p.2 p.1), Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hr0 _ _) (hw1 _)) (abs_nonneg _)
  have i0 : Integrable (fun ω ↦ w ω * posteriorDensity P X ω y) P := by
    refine (integrable_posteriorDensity hX y).mono'
      (hw.mul (hr.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr0 _ _)]
    exact mul_le_of_le_one_left (hr0 _ _) (hw1 ω)
  have iA : Integrable (fun ω ↦ w ω * ∫ x, posteriorDensity P X ω x ∂γ) P :=
    hW1.integral_prod_right.congr (ae_of_all _ fun ω ↦ by
      show ∫ x, w ω * posteriorDensity P X ω x ∂γ = w ω * ∫ x, posteriorDensity P X ω x ∂γ
      exact integral_const_mul _ _)
  have iB : Integrable (fun ω ↦ w ω * ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂γ) P := by
    refine hWy.integral_prod_right.congr (ae_of_all _ fun ω ↦ ?_)
    show ∫ x, ⟪y, x⟫ * (w ω * posteriorDensity P X ω x) ∂γ =
      w ω * ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂γ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  have e1 : ∫ x, posteriorMean P X w x ∂γ = ∫ ω, w ω * ∫ x, posteriorDensity P X ω x ∂γ ∂P := by
    calc ∫ x, posteriorMean P X w x ∂γ = ∫ x, ∫ ω, w ω * posteriorDensity P X ω x ∂P ∂γ :=
          integral_congr_ae (ae_of_all _ fun x ↦ posteriorMean_eq_integral w x)
      _ = ∫ ω, ∫ x, w ω * posteriorDensity P X ω x ∂γ ∂P :=
          integral_integral_swap (f := fun x ω ↦ w ω * posteriorDensity P X ω x) hW1
      _ = ∫ ω, w ω * ∫ x, posteriorDensity P X ω x ∂γ ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ integral_const_mul _ _)
  have e2 : ⟪∫ x, posteriorMean P X w x • x ∂γ, y⟫ =
      ∫ ω, w ω * ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂γ ∂P := by
    rw [real_inner_comm y, ← integral_mul_inner_eq hfm hf1 y]
    calc ∫ x, ⟪y, x⟫ * posteriorMean P X w x ∂γ =
        ∫ x, ∫ ω, ⟪y, x⟫ * (w ω * posteriorDensity P X ω x) ∂P ∂γ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only
          rw [posteriorMean_eq_integral, integral_const_mul]
      _ = ∫ ω, ∫ x, ⟪y, x⟫ * (w ω * posteriorDensity P X ω x) ∂γ ∂P :=
          integral_integral_swap (f := fun x ω ↦ ⟪y, x⟫ * (w ω * posteriorDensity P X ω x)) hWy
      _ = ∫ ω, w ω * ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂γ ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only
          ring
  unfold affineProjection
  rw [e1, e2, posteriorMean_eq_integral w y, ← integral_add iA iB, ← integral_sub i0 ?_]
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    ring
  · exact iA.add iB

end B0142
