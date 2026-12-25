module

public import B0124.OrnsteinUhlenbeck.Derivatives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace B0124

open B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def ornsteinUhlenbeckFDeriv (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∫ z, (f z * mehlerKernel s y z) • innerSL ℝ ((s / (1 - s ^ 2)) • (z - s • y))
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem hasFDerivAt_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (z x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ mehlerKernel s x z)
      (mehlerKernel s x z • innerSL ℝ ((s / (1 - s ^ 2)) • (z - s • x))) x := by
  have h1 := one_sub_sq_pos hs
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ z - s • x)
      (-(s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s).const_sub z
    simpa using this
  have hq := hf.norm_sq
  have hΦ : HasDerivAt (fun t : ℝ ↦ exp (-((n : ℝ) / 2) * log (1 - s ^ 2) +
      (‖z‖ ^ 2 / 2 - t / (2 * (1 - s ^ 2)))))
      (exp (-((n : ℝ) / 2) * log (1 - s ^ 2) + (‖z‖ ^ 2 / 2 - ‖z - s • x‖ ^ 2 /
        (2 * (1 - s ^ 2)))) * (-(1 / (2 * (1 - s ^ 2))))) (‖z - s • x‖ ^ 2) := by
    have := ((((hasDerivAt_id' (‖z - s • x‖ ^ 2)).div_const (2 * (1 - s ^ 2))).const_sub
      (‖z‖ ^ 2 / 2)).const_add (-((n : ℝ) / 2) * log (1 - s ^ 2))).exp
    exact this
  have h := hΦ.comp_hasFDerivAt x hq
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
  · exact mehlerKernel_eq_exp hs w z
  · rw [mehlerKernel_eq_exp hs x z]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, neg_apply, inner_smul_left,
      inner_neg_right, inner_smul_right, ContinuousLinearMap.coe_id', id, conj_trivial]
    field_simp
    ring

theorem hasFDerivAt_ornsteinUhlenbeck_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (ornsteinUhlenbeck s f) (ornsteinUhlenbeckFDeriv s f y) y := by
  have h1 := one_sub_sq_pos hs
  set R := ‖y‖ + 1
  set c0 := ((√(1 - s ^ 2)) ^ n)⁻¹
  have hc0 : 0 ≤ c0 := by positivity
  have hR : ∀ x ∈ Metric.ball y 1, ‖x‖ ≤ R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le x y
    simp only [R]
    linarith
  have hRnn : 0 ≤ R := by positivity
  have heq : ornsteinUhlenbeck s f = fun x ↦ ∫ z, f z * mehlerKernel s x z
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    funext fun x ↦ ornsteinUhlenbeck_eq_integral_mehlerKernel hs x
  have hKm : ∀ x, Measurable fun z ↦ mehlerKernel s x z := fun x ↦
    ((continuous_mehlerKernel (n := n) s).comp
      (Continuous.prodMk continuous_const continuous_id)).measurable
  rw [heq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y one_pos)
    (F := fun x z ↦ f z * mehlerKernel s x z)
    (F' := fun x z ↦ (f z * mehlerKernel s x z) • innerSL ℝ ((s / (1 - s ^ 2)) • (z - s • x)))
    (bound := fun z ↦ c0 * (1 - s ^ 2)⁻¹ * (1 + R) * ((1 + ‖z‖) ^ 1 *
      exp (R / (1 - s ^ 2) * ‖z‖)))
    (Eventually.of_forall fun x ↦ (hf.mul (hKm x)).aestronglyMeasurable) ?_ ?_
    (ae_of_all _ fun z x hx ↦ ?_) ((integrable_mul_exp_norm 1 (R / (1 - s ^ 2))).const_mul _)
    (ae_of_all _ fun z x _ ↦ ?_)
  · refine integrable_mul_of_abs_le_one hf hf1 (hKm y) (C := c0) (β := ‖y‖ / (1 - s ^ 2))
      (m := 0) fun z ↦ ?_
    rw [abs_of_pos (mehlerKernel_pos hs y z), pow_zero, one_mul]
    exact mehlerKernel_le hs le_rfl z
  · exact (hf.mul (hKm y)).aestronglyMeasurable.smul
      ((innerSL ℝ).continuous.comp (by fun_prop)).aestronglyMeasurable
  · have hK := mehlerKernel_le hs (hR x hx) z
    have hKp := (mehlerKernel_pos hs x z).le
    have hG : ‖(s / (1 - s ^ 2)) • (z - s • x)‖ ≤ (1 - s ^ 2)⁻¹ * (‖z‖ + R) :=
      (norm_smul_sub_smul_le hs x z).trans (by gcongr; exact hR x hx)
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hKp]
    have hz := norm_nonneg z
    have hb : (1 - s ^ 2)⁻¹ * (‖z‖ + R) ≤ (1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖z‖) ^ 1 := by
      rw [pow_one, mul_assoc]
      gcongr
      nlinarith
    calc |f z| * mehlerKernel s x z * ‖(s / (1 - s ^ 2)) • (z - s • x)‖ ≤
        1 * (c0 * exp (R / (1 - s ^ 2) * ‖z‖)) * ((1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖z‖) ^ 1) :=
          mul_le_mul (mul_le_mul (hf1 z) hK hKp zero_le_one) (hG.trans hb) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  · exact ((hasFDerivAt_mehlerKernel hs z x).const_mul (f z)).congr_fderiv (smul_smul _ _ _)

theorem ornsteinUhlenbeckFDeriv_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y v : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckFDeriv s f y v = ornsteinUhlenbeckGradient s f y v := by
  have hc : HasDerivAt (fun θ : ℝ ↦ y + θ • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hT : HasFDerivAt (ornsteinUhlenbeck s f) (ornsteinUhlenbeckFDeriv s f y)
      (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_ornsteinUhlenbeck_of_abs_le_one hf hf1 hs y
  have h2 := hT.comp_hasDerivAt (0 : ℝ) hc
  exact h2.unique
    (hasDerivAt_ornsteinUhlenbeck_line_of_abs_le_one hf hf1 hs y v)

theorem norm_ornsteinUhlenbeckFDeriv_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖ornsteinUhlenbeckFDeriv s f y‖ ≤ |s| / √(1 - s ^ 2) := by
  have h1 := one_sub_sq_pos hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ornsteinUhlenbeckFDeriv_apply hf hf1 hs, Real.norm_eq_abs]
  have hlin : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n)),
      ornsteinUhlenbeckGradient s f y (c • u) = c * ornsteinUhlenbeckGradient s f y u := by
    intro c u
    unfold ornsteinUhlenbeckGradient
    rw [← integral_const_mul]
    congr 1
    ext z
    rw [inner_smul_right]
    ring
  rcases eq_or_ne v 0 with rfl | hv
  · have := hlin 0 0
    rw [zero_smul, zero_mul] at this
    rw [this, abs_zero, norm_zero, mul_zero]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    calc |ornsteinUhlenbeckGradient s f y v| =
        ‖v‖ * |ornsteinUhlenbeckGradient s f y (‖v‖⁻¹ • v)| := by
          conv_lhs => rw [hv']
          rw [hlin, abs_mul, abs_of_pos hn]
      _ ≤ ‖v‖ * (|s| / √(1 - s ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_ornsteinUhlenbeckGradient_le hf1 hs y hu) hn.le
      _ = |s| / √(1 - s ^ 2) * ‖v‖ := mul_comm _ _

end B0124
