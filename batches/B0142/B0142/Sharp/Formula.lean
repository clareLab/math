module

public import B0142.Expansion.Attainment
public import B0142.Stein.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem likelihood_add (hX : Measurable X) {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v)
    {C : ℝ} (huC : ∀ ω, |u ω| ≤ C) (hvC : ∀ ω, |v ω| ≤ C) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X (fun ω ↦ u ω + v ω) y = likelihood P X u y + likelihood P X v y := by
  unfold likelihood
  rw [← integral_add (integrable_mul_likelihoodRatio hu.aestronglyMeasurable huC hX y)
    (integrable_mul_likelihoodRatio hv.aestronglyMeasurable hvC hX y)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  ring

omit [IsProbabilityMeasure P] in
theorem likelihood_const_mul (c : ℝ) (u : Ω → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X (fun ω ↦ c * u ω) y = c * likelihood P X u y := by
  unfold likelihood
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  ring

theorem sq_likelihood_le (hX : Measurable X) {u : Ω → ℝ} (hu : Measurable u) {C : ℝ}
    (huC : ∀ ω, |u ω| ≤ C) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X u y ^ 2 ≤ likelihood P X (fun ω ↦ u ω ^ 2) y * marginalDensity P X y := by
  have hκm : Measurable fun ω ↦ likelihoodRatio (X ω) y :=
    measurable_likelihoodRatio.comp (hX.prodMk measurable_const)
  have hC2 : ∀ ω, |u ω ^ 2| ≤ C ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (huC ω) 2
  have hk : ∀ ω, 0 ≤ likelihoodRatio (X ω) y := fun ω ↦ (likelihoodRatio_pos _ _).le
  have i1 : Integrable (fun ω ↦ (u ω * √(likelihoodRatio (X ω) y)) ^ 2) P := by
    refine (integrable_mul_likelihoodRatio (hu.pow_const 2).aestronglyMeasurable hC2 hX y).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [mul_pow, Real.sq_sqrt (hk ω)]
  have i2 : Integrable (fun ω ↦ √(likelihoodRatio (X ω) y) ^ 2) P := by
    refine (integrable_likelihoodRatio_comp hX y).congr (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [Real.sq_sqrt (hk ω)]
  have h := sq_integral_mul_le (μ := P) (f := fun ω ↦ u ω * √(likelihoodRatio (X ω) y))
    (g := fun ω ↦ √(likelihoodRatio (X ω) y)) (hu.mul hκm.sqrt).aestronglyMeasurable
    hκm.sqrt.aestronglyMeasurable i1 i2
  have e1 : ∀ ω, u ω * √(likelihoodRatio (X ω) y) * √(likelihoodRatio (X ω) y) =
      u ω * likelihoodRatio (X ω) y := fun ω ↦ by
    rw [mul_assoc, Real.mul_self_sqrt (hk ω)]
  have e2 : ∀ ω, (u ω * √(likelihoodRatio (X ω) y)) ^ 2 = u ω ^ 2 * likelihoodRatio (X ω) y :=
    fun ω ↦ by rw [mul_pow, Real.sq_sqrt (hk ω)]
  have e3 : ∀ ω, √(likelihoodRatio (X ω) y) ^ 2 = likelihoodRatio (X ω) y := fun ω ↦
    Real.sq_sqrt (hk ω)
  simp only [e1, e2, e3] at h
  unfold likelihood marginalDensity
  exact h

theorem integrable_sq_likelihood_div (hX : Measurable X) {u : Ω → ℝ} (hu : Measurable u) {C : ℝ}
    (huC : ∀ ω, |u ω| ≤ C) :
    Integrable (fun y ↦ likelihood P X u y ^ 2 / marginalDensity P X y)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_marginalDensity (P := P) hX).const_mul (C ^ 2)).mono'
    (((measurable_likelihood (P := P) hX hu).pow_const 2).div
      (measurable_marginalDensity (P := P) hX)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hS : 0 < marginalDensity P X y := marginalDensity_pos (P := P) hX y
  have h1 := abs_likelihood_le (P := P) hX huC y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hS.le), div_le_iff₀ hS]
  have h2 : likelihood P X u y ^ 2 ≤ (C * marginalDensity P X y) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc likelihood P X u y ^ 2 ≤ (C * marginalDensity P X y) ^ 2 := h2
    _ = C ^ 2 * marginalDensity P X y * marginalDensity P X y := by ring

theorem integral_sq_likelihood_div_le (hX : Measurable X) {u : Ω → ℝ} (hu : Measurable u) {C : ℝ}
    (huC : ∀ ω, |u ω| ≤ C) :
    ∫ y, likelihood P X u y ^ 2 / marginalDensity P X y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ ω, u ω ^ 2 ∂P := by
  have hC2 : ∀ ω, |u ω ^ 2| ≤ C ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (huC ω) 2
  rw [← integral_likelihood hX (hu.pow_const 2) hC2]
  refine integral_mono (integrable_sq_likelihood_div hX hu huC)
    (integrable_likelihood hX (hu.pow_const 2) hC2) fun y ↦ ?_
  rw [div_le_iff₀ (marginalDensity_pos (P := P) hX y)]
  exact sq_likelihood_le hX hu huC y

theorem add_sq_le_of_pos {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2 := by
  have e : (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2 - (a + b) ^ 2 = (θ * a - b) ^ 2 / θ := by
    field_simp
    ring
  have := div_nonneg (sq_nonneg (θ * a - b)) hθ.le
  linarith

theorem integral_sq_likelihood_add_le (hX : Measurable X) {u v : Ω → ℝ} (hu : Measurable u)
    (hv : Measurable v) {C : ℝ} (huC : ∀ ω, |u ω| ≤ C) (hvC : ∀ ω, |v ω| ≤ C) {θ : ℝ}
    (hθ : 0 < θ) :
    ∫ y, likelihood P X (fun ω ↦ u ω + v ω) y ^ 2 / marginalDensity P X y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      (1 + θ) * ∫ y, likelihood P X u y ^ 2 / marginalDensity P X y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) +
      (1 + 1 / θ) * ∫ y, likelihood P X v y ^ 2 / marginalDensity P X y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have huvC : ∀ ω, |u ω + v ω| ≤ C + C := fun ω ↦
    (abs_add_le _ _).trans (add_le_add (huC ω) (hvC ω))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_sq_likelihood_div hX hu huC).const_mul _)
    ((integrable_sq_likelihood_div hX hv hvC).const_mul _)]
  refine integral_mono (integrable_sq_likelihood_div hX (hu.add hv) huvC)
    (((integrable_sq_likelihood_div hX hu huC).const_mul _).add
      ((integrable_sq_likelihood_div hX hv hvC).const_mul _)) fun y ↦ ?_
  have hS : 0 < marginalDensity P X y := marginalDensity_pos (P := P) hX y
  simp only
  rw [likelihood_add hX hu hv huC hvC y, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (add_sq_le_of_pos hθ _ _) hS.le

theorem varianceCondExp_eq_sum {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)}
    {χ : α → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P) {K : ℕ}
    {f : α → EuclideanSpace ℝ (Fin K)} (hf : Measurable f) {ρ : ℝ} (hρ : ∀ τ, ‖f τ‖ ≤ ρ) :
    varianceCondExp P (fun ω ↦ f (T ω)) (fun ω ↦ χ (T ω) + G ω) =
      ∑ a, ∫ y, likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ f (T ω) a - ∫ ω', f (T ω') a ∂P) y ^ 2 /
        marginalDensity P (fun ω ↦ χ (T ω)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set e := EuclideanSpace.basisFun (Fin K) ℝ with he
  have hX : Measurable fun ω ↦ χ (T ω) := hχ.comp hT
  have hYm : Measurable fun ω ↦ χ (T ω) + G ω := hX.add hG
  have hmle : MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := hYm.comap_le
  have hFm : Measurable fun ω ↦ f (T ω) := hf.comp hT
  have hFi : Integrable (fun ω ↦ f (T ω)) P :=
    Integrable.of_bound hFm.aestronglyMeasurable ρ (ae_of_all _ fun ω ↦ hρ (T ω))
  set c := ∫ ω, f (T ω) ∂P with hc
  have he1 : ∀ a, ‖e a‖ = 1 := fun a ↦ e.orthonormal.1 a
  set w : Fin K → α → ℝ := fun a τ ↦ ⟪e a, f τ⟫ with hwdef
  have hwe : ∀ a τ, w a τ = f τ a := fun a τ ↦ EuclideanSpace.basisFun_inner (x := f τ) (i := a)
  have hwm : ∀ a, Measurable (w a) := fun a ↦
    (continuous_const.inner continuous_id).measurable.comp hf
  have hwb : ∀ a τ, |w a τ| ≤ ρ := by
    intro a τ
    have h := abs_real_inner_le_norm (e a) (f τ)
    rw [he1 a, one_mul] at h
    exact h.trans (hρ τ)
  have hint : ∀ a, ∫ ω, w a (T ω) ∂P = ⟪e a, c⟫ := fun a ↦ integral_inner hFi (e a)
  set Z := P[fun ω ↦ f (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance]
    with hZ
  have hZm : Measurable Z := (stronglyMeasurable_condExp.mono hmle).measurable
  have hcomm : ∀ a, ∀ᵐ ω ∂P, ⟪e a, Z ω - c⟫ =
      P[fun ω ↦ w a (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance] ω -
        ∫ ω, w a (T ω) ∂P := by
    intro a
    have h := (innerSL ℝ (e a)).comp_condExp_comm
      (m := MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance) hFi
    have hfun : (fun ω ↦ w a (T ω)) = ⇑(innerSL ℝ (e a)) ∘ fun ω ↦ f (T ω) := by
      funext ω
      simp [hwdef]
    rw [hint, hfun]
    filter_upwards [h] with ω hω
    simp only [Function.comp_apply, innerSL_apply_apply] at hω
    rw [inner_sub_right, hZ, hω]
  have hintsq : ∀ a, Integrable (fun ω ↦ ⟪e a, Z ω - c⟫ ^ 2) P := by
    intro a
    have hb := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (R := ρ)
      (m := MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance)
      (f := fun ω ↦ w a (T ω)) (ae_of_all _ fun ω ↦ hwb a (T ω))
    have hc1 : |∫ ω, w a (T ω) ∂P| ≤ ρ := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := ρ)
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hwb a (T ω)))
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    have hm3 : Measurable fun ω ↦ ⟪e a, Z ω - c⟫ ^ 2 :=
      (measurable_const.inner (hZm.sub_const c)).pow_const 2
    refine Integrable.of_bound hm3.aestronglyMeasurable ((2 * ρ) ^ 2) ?_
    filter_upwards [hb, hcomm a] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), h2]
    have h3 : |P[fun ω ↦ w a (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω)
        inferInstance] ω - ∫ ω, w a (T ω) ∂P| ≤ 2 * ρ := by
      have := abs_sub (P[fun ω ↦ w a (T ω) | MeasurableSpace.comap
        (fun ω ↦ χ (T ω) + G ω) inferInstance] ω) (∫ ω, w a (T ω) ∂P)
      linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hstep : ∀ a, ∫ ω, ⟪e a, Z ω - c⟫ ^ 2 ∂P =
      ∫ y, likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ f (T ω) a - ∫ ω', f (T ω') a ∂P) y ^ 2 /
        marginalDensity P (fun ω ↦ χ (T ω)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro a
    have h1 := integral_sq_condExp_sub_eq (T := T) (χ := χ) hT hG hχ hGlaw hind (hwm a) (hwb a)
    have h2 : ∫ ω, ⟪e a, Z ω - c⟫ ^ 2 ∂P = ∫ ω, (P[fun ω ↦ w a (T ω) | MeasurableSpace.comap
        (fun ω ↦ χ (T ω) + G ω) inferInstance] ω - ∫ ω, w a (T ω) ∂P) ^ 2 ∂P :=
      integral_congr_ae ((hcomm a).mono fun ω h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)
    rw [h2, h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [likelihood_sub_mul_eq hX (w := fun ω ↦ w a (T ω)) ((hwm a).comp hT)
      (fun ω ↦ hwb a (T ω))]
    unfold likelihood
    simp only [hwe]
  unfold varianceCondExp
  rw [← hZ]
  have hsq : ∀ x : EuclideanSpace ℝ (Fin K), ‖x‖ ^ 2 = ∑ a, ⟪e a, x⟫ ^ 2 := fun x ↦
    (e.sum_sq_inner_right x).symm
  simp_rw [hsq]
  rw [integral_finsetSum _ fun a _ ↦ hintsq a]
  exact Finset.sum_congr rfl fun a _ ↦ hstep a

end B0142
