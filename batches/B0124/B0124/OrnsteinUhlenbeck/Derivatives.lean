module

public import B0070.Interpolation.Bounds

@[expose] public section

namespace B0124

open B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def ornsteinUhlenbeckGradient (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, f z * (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫)
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def ornsteinUhlenbeckHessian (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, f z * (mehlerKernel s y z *
    (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def ornsteinUhlenbeckTimeDerivative (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, f z * (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) +
    ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2))
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem integrable_mul_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k) {C β : ℝ} {m : ℕ}
    (hb : ∀ z, |k z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖))) :
    Integrable (fun z ↦ f z * k z) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ((integrable_mul_exp_norm m β).const_mul C).mono'
    (hf.mul hk).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f z| ≤ 1 := by
    exact hf1 _
  calc |f z| * |k z| ≤ 1 * |k z| := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hb z

theorem hasDerivAt_integral_mul_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {k k' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ ε C β : ℝ} {m : ℕ}
    (hε : 0 < ε) (hk : ∀ θ, Measurable (k θ)) (hk' : Measurable (k' θ₀))
    (hb0 : ∀ z, |k θ₀ z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (hb : ∀ θ ∈ Metric.ball θ₀ ε, ∀ z, |k' θ z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (hd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ z, HasDerivAt (fun θ ↦ k θ z) (k' θ z) θ) :
    HasDerivAt (fun θ ↦ ∫ z, f z * k θ z ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
      (∫ z, f z * k' θ₀ z ∂stdGaussian (EuclideanSpace ℝ (Fin n))) θ₀ := by
  have hind : ∀ z, |f z| ≤ 1 := fun z ↦ by
    exact hf1 _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ₀ hε)
    (Eventually.of_forall fun θ ↦ (hf.mul (hk θ)).aestronglyMeasurable)
    (integrable_mul_of_abs_le_one hf hf1 (hk θ₀) hb0)
    (hf.mul hk').aestronglyMeasurable
    (bound := fun z ↦ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (ae_of_all _ fun z θ hθ ↦ ?_) ((integrable_mul_exp_norm m β).const_mul C)
    (ae_of_all _ fun z θ hθ ↦ ((hd θ hθ z).const_mul _))).2
  rw [Real.norm_eq_abs, abs_mul]
  calc |f z| * |k' θ z| ≤ 1 * |k' θ z| := by gcongr; exact hind z
    _ ≤ _ := by rw [one_mul]; exact hb θ hθ z

theorem ornsteinUhlenbeck_eq_integral_mehlerKernel {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (f) y =
      ∫ z, f z * mehlerKernel s y z ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  integral_comp_eq_integral_mul_mehlerKernel hs y _

theorem hasDerivAt_ornsteinUhlenbeck_line_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun θ : ℝ ↦ ornsteinUhlenbeck s (f) (y + θ • e))
      (ornsteinUhlenbeckGradient s f y e) 0 := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  set R := ‖y‖ + ‖e‖
  set c0 := ((√(1 - s ^ 2)) ^ n)⁻¹
  have hc0 : 0 ≤ c0 := by positivity
  have hR : ∀ θ ∈ Metric.ball (0 : ℝ) 1, ‖y + θ • e‖ ≤ R := by
    intro θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    calc ‖y + θ • e‖ ≤ ‖y‖ + ‖θ • e‖ := norm_add_le _ _
      _ = ‖y‖ + |θ| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y‖ + 1 * ‖e‖ := by gcongr
      _ = R := by ring
  have hR0 : ‖y + (0 : ℝ) • e‖ ≤ R := hR 0 (Metric.mem_ball_self one_pos)
  have hRnn : 0 ≤ R := by positivity
  simp_rw [ornsteinUhlenbeck_eq_integral_mehlerKernel hs]
  have key := hasDerivAt_integral_mul_of_abs_le_one (f := f) hf hf1 (θ₀ := 0) (ε := 1)
    (k := fun θ z ↦ mehlerKernel s (y + θ • e) z)
    (k' := fun θ z ↦ mehlerKernel s (y + θ • e) z *
      ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫)
    (C := c0 * ((1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖e‖))) (β := R / (1 - s ^ 2)) (m := 1)
    one_pos (fun θ ↦ by
      have := continuous_mehlerKernel (n := n) s
      exact (this.comp (Continuous.prodMk continuous_const continuous_id)).measurable)
    (by
      have := continuous_mehlerKernel (n := n) s
      exact ((this.comp (Continuous.prodMk continuous_const continuous_id)).mul
        (by fun_prop)).measurable)
    (fun z ↦ ?_) (fun θ hθ z ↦ ?_) (fun θ _ z ↦ hasDerivAt_mehlerKernel_line hs y z e θ)
  · simpa [ornsteinUhlenbeckGradient] using key
  · rw [abs_of_pos (mehlerKernel_pos hs _ _)]
    refine (mehlerKernel_le hs hR0 z).trans ?_
    have h2 : 1 ≤ (1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖e‖) * (1 + ‖z‖) ^ 1 := by
      have : 1 ≤ (1 - s ^ 2)⁻¹ := one_le_inv₀ h1 |>.2 (by nlinarith)
      have : (1 : ℝ) ≤ 1 + R := by linarith
      have : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
      have : (1 : ℝ) ≤ (1 + ‖z‖) ^ 1 := by rw [pow_one]; linarith [norm_nonneg z]
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have he := exp_pos (R / (1 - s ^ 2) * ‖z‖)
    calc c0 * exp (R / (1 - s ^ 2) * ‖z‖) ≤ c0 * (((1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖e‖) *
        (1 + ‖z‖) ^ 1) * exp (R / (1 - s ^ 2) * ‖z‖)) := by
          gcongr
          nlinarith
      _ = _ := by ring
  · have hK := mehlerKernel_pos hs (y + θ • e) z
    rw [abs_mul, abs_of_pos hK]
    have hG : |⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫| ≤
        (1 - s ^ 2)⁻¹ * (‖z‖ + R) * ‖e‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact (norm_smul_sub_smul_le hs _ _).trans (by gcongr; exact hR θ hθ)
    have hk := mehlerKernel_le hs (hR θ hθ) z
    have hz := norm_nonneg z
    have hb1 : (1 - s ^ 2)⁻¹ * (‖z‖ + R) * ‖e‖ ≤
        (1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖e‖) * (1 + ‖z‖) ^ 1 := by
      rw [pow_one]
      have : 0 ≤ (1 - s ^ 2)⁻¹ := by positivity
      have : ‖z‖ + R ≤ (1 + R) * (1 + ‖z‖) := by nlinarith
      have : ‖e‖ ≤ 1 + ‖e‖ := by linarith
      calc (1 - s ^ 2)⁻¹ * (‖z‖ + R) * ‖e‖ ≤ (1 - s ^ 2)⁻¹ * ((1 + R) * (1 + ‖z‖)) *
          (1 + ‖e‖) := by gcongr
        _ = _ := by ring
    calc mehlerKernel s (y + θ • e) z * |⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫|
        ≤ (c0 * exp (R / (1 - s ^ 2) * ‖z‖)) * ((1 - s ^ 2)⁻¹ * (1 + R) * (1 + ‖e‖) *
          (1 + ‖z‖) ^ 1) := mul_le_mul hk (hG.trans hb1) (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem hasDerivAt_ornsteinUhlenbeckGradient_line {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    HasDerivAt (fun θ : ℝ ↦ ornsteinUhlenbeckGradient s f (y + θ • e) e)
      (ornsteinUhlenbeckHessian s f y e) 0 := by
  have h1 := one_sub_sq_pos hs
  set R := ‖y‖ + ‖e‖
  set c0 := ((√(1 - s ^ 2)) ^ n)⁻¹
  have hc0 : 0 ≤ c0 := by positivity
  have hR : ∀ θ ∈ Metric.ball (0 : ℝ) 1, ‖y + θ • e‖ ≤ R := by
    intro θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    calc ‖y + θ • e‖ ≤ ‖y‖ + ‖θ • e‖ := norm_add_le _ _
      _ = ‖y‖ + |θ| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y‖ + 1 * ‖e‖ := by gcongr
      _ = R := by ring
  have hR0 : ‖y + (0 : ℝ) • e‖ ≤ R := hR 0 (Metric.mem_ball_self one_pos)
  have hRnn : 0 ≤ R := by positivity
  have hinv : 1 ≤ (1 - s ^ 2)⁻¹ := one_le_inv₀ h1 |>.2 (by nlinarith)
  set M := (1 - s ^ 2)⁻¹
  have hbound : ∀ θ ∈ Metric.ball (0 : ℝ) 1, ∀ z,
      mehlerKernel s (y + θ • e) z * (⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫ ^ 2 +
        M) ≤ c0 * (2 * M ^ 2 * (1 + R) ^ 2) * ((1 + ‖z‖) ^ 2 * exp (R / (1 - s ^ 2) * ‖z‖)) := by
    intro θ hθ z
    have hk := mehlerKernel_le hs (hR θ hθ) z
    have hK := (mehlerKernel_pos hs (y + θ • e) z).le
    have hG : ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫ ^ 2 ≤ (M * (‖z‖ + R)) ^ 2 := by
      have h2 : |⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫| ≤ M * (‖z‖ + R) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [he, mul_one]
        exact (norm_smul_sub_smul_le hs _ _).trans (by gcongr; exact hR θ hθ)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hz := norm_nonneg z
    have h3 : (M * (‖z‖ + R)) ^ 2 + M ≤ 2 * M ^ 2 * (1 + R) ^ 2 * (1 + ‖z‖) ^ 2 := by
      have h4 : ‖z‖ + R ≤ (1 + R) * (1 + ‖z‖) := by nlinarith
      have h5 : M ≤ M ^ 2 := by nlinarith
      have h6 : 1 ≤ (1 + R) ^ 2 * (1 + ‖z‖) ^ 2 := by
        have : (1 : ℝ) ≤ (1 + R) * (1 + ‖z‖) := by nlinarith
        nlinarith
      have h7 : (M * (‖z‖ + R)) ^ 2 ≤ M ^ 2 * ((1 + R) ^ 2 * (1 + ‖z‖) ^ 2) := by
        have h8 : (‖z‖ + R) ^ 2 ≤ ((1 + R) * (1 + ‖z‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
        calc (M * (‖z‖ + R)) ^ 2 = M ^ 2 * (‖z‖ + R) ^ 2 := by ring
          _ ≤ M ^ 2 * ((1 + R) * (1 + ‖z‖)) ^ 2 := by gcongr
          _ = _ := by ring
      nlinarith
    calc mehlerKernel s (y + θ • e) z * (⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫ ^ 2 + M)
        ≤ (c0 * exp (R / (1 - s ^ 2) * ‖z‖)) * (2 * M ^ 2 * (1 + R) ^ 2 * (1 + ‖z‖) ^ 2) :=
          mul_le_mul hk (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have key := hasDerivAt_integral_mul_of_abs_le_one (f := f) hf hf1 (θ₀ := 0) (ε := 1)
    (k := fun θ z ↦ mehlerKernel s (y + θ • e) z *
      ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫)
    (k' := fun θ z ↦ mehlerKernel s (y + θ • e) z *
      (⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))
    (C := c0 * (2 * M ^ 2 * (1 + R) ^ 2)) (β := R / (1 - s ^ 2)) (m := 2)
    one_pos (fun θ ↦ by
      have := continuous_mehlerKernel (n := n) s
      exact ((this.comp (Continuous.prodMk continuous_const continuous_id)).mul
        (by fun_prop)).measurable)
    (by
      have := continuous_mehlerKernel (n := n) s
      exact ((this.comp (Continuous.prodMk continuous_const continuous_id)).mul
        (by fun_prop)).measurable)
    (fun z ↦ ?_) (fun θ hθ z ↦ ?_) (fun θ _ z ↦ ?_)
  · simpa [ornsteinUhlenbeckGradient, ornsteinUhlenbeckHessian] using key
  · have hK := (mehlerKernel_pos hs (y + (0 : ℝ) • e) z).le
    refine le_trans ?_ (hbound 0 (Metric.mem_ball_self one_pos) z)
    rw [abs_mul, abs_of_nonneg hK]
    refine mul_le_mul_of_nonneg_left ?_ hK
    set x := ⟪(s / (1 - s ^ 2)) • (z - s • (y + (0 : ℝ) • e)), e⟫
    nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
  · have hK := (mehlerKernel_pos hs (y + θ • e) z).le
    refine le_trans ?_ (hbound θ hθ z)
    rw [abs_mul, abs_of_nonneg hK]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hss : s ^ 2 / (1 - s ^ 2) ≤ M := by
      rw [div_eq_mul_inv]
      have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      nlinarith
    have hss0 : 0 ≤ s ^ 2 / (1 - s ^ 2) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫]
  · have h := (hasDerivAt_mehlerKernel_line hs y z e θ).mul
      (hasDerivAt_inner_line (s := s) y z e he θ)
    convert h using 1
    ring

theorem hasDerivAt_ornsteinUhlenbeck_time_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ ornsteinUhlenbeck s (f) y)
      (ornsteinUhlenbeckTimeDerivative s₀ f y) s₀ := by
  have habs : |s₀| < 1 := abs_lt.2 ⟨hs₀.1, hs₀.2⟩
  set ε := (1 - |s₀|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set σ := (1 + |s₀|) / 2
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσ0 : 0 ≤ σ := by simp only [σ]; linarith [abs_nonneg s₀]
  have hball : ∀ s ∈ Metric.ball s₀ ε, |s| ≤ σ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s s₀
    simp only [σ, ε] at hs ⊢
    linarith
  have hmem : ∀ s ∈ Metric.ball s₀ ε, s ∈ Ioo (-1 : ℝ) 1 := by
    intro s hs
    have := abs_le.1 (hball s hs)
    exact ⟨by linarith, by linarith⟩
  set mσ := 1 - σ ^ 2
  have hmσ : 0 < mσ := by simp only [mσ]; nlinarith
  set M := mσ⁻¹
  have hle : ∀ s ∈ Metric.ball s₀ ε, mσ ≤ 1 - s ^ 2 := by
    intro s hs
    have := hball s hs
    have : s ^ 2 ≤ σ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    simp only [mσ]
    linarith
  have hMs : ∀ s ∈ Metric.ball s₀ ε, (1 - s ^ 2)⁻¹ ≤ M := fun s hs ↦ inv_anti₀ hmσ (hle s hs)
  set c1 := ((√mσ) ^ n)⁻¹
  have hc1 : 0 ≤ c1 := by positivity
  set β := ‖y‖ * M
  have hK : ∀ s ∈ Metric.ball s₀ ε, ∀ z, mehlerKernel s y z ≤ c1 * exp (β * ‖z‖) := by
    intro s hs z
    refine (mehlerKernel_le (hmem s hs) le_rfl z).trans ?_
    have h1 : ((√(1 - s ^ 2)) ^ n)⁻¹ ≤ c1 :=
      inv_anti₀ (pow_pos (Real.sqrt_pos.2 hmσ) n)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hle s hs)) n)
    have h2 : ‖y‖ / (1 - s ^ 2) * ‖z‖ ≤ β * ‖z‖ := by
      gcongr
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hMs s hs) (norm_nonneg y)
    gcongr
  set C := c1 * (((n : ℝ) + 2) * M ^ 2 * (1 + ‖y‖) ^ 2)
  have hev : (fun s ↦ ornsteinUhlenbeck s (f) y) =ᶠ[𝓝 s₀]
      fun s ↦ ∫ z, f z * mehlerKernel s y z
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    exact ornsteinUhlenbeck_eq_integral_mehlerKernel (hmem s hs) y
  have key := hasDerivAt_integral_mul_of_abs_le_one (f := f) hf hf1 (θ₀ := s₀) (ε := ε)
    (k := fun s z ↦ mehlerKernel s y z)
    (k' := fun s z ↦ mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) + ⟪z - s • y, y⟫ /
      (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2))
    (C := C) (β := β) (m := 2) hε
    (fun s ↦ ((continuous_mehlerKernel (n := n) s).comp
      (Continuous.prodMk continuous_const continuous_id)).measurable)
    (by
      exact (((continuous_mehlerKernel (n := n) s₀).comp
        (Continuous.prodMk continuous_const continuous_id)).mul (by fun_prop)).measurable)
    (fun z ↦ ?_) (fun s hs z ↦ ?_) (fun s hs z ↦ hasDerivAt_mehlerKernel_time (hmem s hs) y z)
  · exact key.congr_of_eventuallyEq hev
  · have hs₀' : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
    rw [abs_of_pos (mehlerKernel_pos hs₀ y z)]
    refine (hK s₀ hs₀' z).trans ?_
    have h1 : 1 ≤ ((n : ℝ) + 2) * M ^ 2 * (1 + ‖y‖) ^ 2 * (1 + ‖z‖) ^ 2 := by
      have hM1 : 1 ≤ M := one_le_inv₀ hmσ |>.2 (by simp only [mσ]; nlinarith)
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
      have : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
      have : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have he := exp_pos (β * ‖z‖)
    calc c1 * exp (β * ‖z‖) ≤ c1 * ((((n : ℝ) + 2) * M ^ 2 * (1 + ‖y‖) ^ 2 * (1 + ‖z‖) ^ 2) *
        exp (β * ‖z‖)) := by gcongr; nlinarith
      _ = _ := by simp only [C]; ring
  · rw [abs_mul, abs_of_pos (mehlerKernel_pos (hmem s hs) y z)]
    have h2 := abs_logDeriv_mehlerKernel_le (hmem s hs) (hMs s hs) y z
    calc mehlerKernel s y z * |(n : ℝ) * s / (1 - s ^ 2) + ⟪z - s • y, y⟫ / (1 - s ^ 2) -
          s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2|
        ≤ (c1 * exp (β * ‖z‖)) * (((n : ℝ) + 2) * M ^ 2 * (1 + ‖y‖) ^ 2 * (1 + ‖z‖) ^ 2) :=
          mul_le_mul (hK s hs z) h2 (abs_nonneg _) (by positivity)
      _ = _ := by simp only [C]; ring

theorem integrable_mul_mehlerKernel_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k) {C : ℝ} {m : ℕ}
    (hb : ∀ z, |k z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun z ↦ f z * (mehlerKernel s y z * k z))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hm : Measurable (fun z ↦ mehlerKernel s y z * k z) :=
    (((continuous_mehlerKernel (n := n) s).comp
      (Continuous.prodMk continuous_const continuous_id)).measurable).mul hk
  refine integrable_mul_of_abs_le_one hf hf1 hm (C := ((√(1 - s ^ 2)) ^ n)⁻¹ * C)
    (β := ‖y‖ / (1 - s ^ 2)) (m := m) fun z ↦ ?_
  rw [abs_mul, abs_of_pos (mehlerKernel_pos hs y z)]
  have h1 := mehlerKernel_le hs (le_refl ‖y‖) z
  calc mehlerKernel s y z * |k z| ≤ (((√(1 - s ^ 2)) ^ n)⁻¹ * exp (‖y‖ / (1 - s ^ 2) * ‖z‖)) *
      (C * (1 + ‖z‖) ^ m) := mul_le_mul h1 (hb z) (abs_nonneg _) (by positivity)
    _ = _ := by ring


theorem integrable_ornsteinUhlenbeckGradient_integrand {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ f z *
      (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  integrable_mul_mehlerKernel_mul hf hf1 hs y (by fun_prop)
    (abs_inner_smul_sub_smul_le hs y · e)

theorem integrable_ornsteinUhlenbeckHessian_integrand {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ f z * (mehlerKernel s y z *
      (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2))))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set D := (1 - s ^ 2)⁻¹ * (1 + ‖y‖) * ‖e‖
  have hD : 0 ≤ D := by have := one_sub_sq_pos hs; positivity
  refine integrable_mul_mehlerKernel_mul hf hf1 hs y (by fun_prop)
    (C := D ^ 2 + s ^ 2 / (1 - s ^ 2)) (m := 2) fun z ↦ ?_
  have h1 := abs_inner_smul_sub_smul_le hs y z e
  have h0 : 0 ≤ s ^ 2 / (1 - s ^ 2) := by have := one_sub_sq_pos hs; positivity
  have hz : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
  set x := ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫
  have h2 : x ^ 2 ≤ D ^ 2 * (1 + ‖z‖) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h1) 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem integrable_ornsteinUhlenbeckTimeDerivative_integrand {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ f z * (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) +
      ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  integrable_mul_mehlerKernel_mul hf hf1 hs y (by fun_prop)
    (abs_logDeriv_mehlerKernel_le hs le_rfl y)

theorem ornsteinUhlenbeckTimeDerivative_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    s * ornsteinUhlenbeckTimeDerivative s f y =
      ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫ *
          ornsteinUhlenbeckGradient s f y (EuclideanSpace.basisFun (Fin n) ℝ i) -
        ∑ i, ornsteinUhlenbeckHessian s f y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  unfold ornsteinUhlenbeckTimeDerivative ornsteinUhlenbeckGradient ornsteinUhlenbeckHessian
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦
      (integrable_ornsteinUhlenbeckGradient_integrand hf hf1 hs y (b i)).const_mul _,
    ← integral_finsetSum _ fun i _ ↦
      integrable_ornsteinUhlenbeckHessian_integrand hf hf1 hs y (b i),
    ← integral_sub (integrable_finsetSum _ fun i _ ↦
      (integrable_ornsteinUhlenbeckGradient_integrand hf hf1 hs y (b i)).const_mul _)
      (integrable_finsetSum _ fun i _ ↦
        integrable_ornsteinUhlenbeckHessian_integrand hf hf1 hs y (b i))]
  congr 1
  ext z
  have h := mul_logDeriv_mehlerKernel_eq_sum s hs y z
  calc s * (f z * (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)))
      = f z * mehlerKernel s y z * (s * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)) := by ring
    _ = _ := by
      rw [h, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

theorem ornsteinUhlenbeckGradient_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckGradient s f y e = s / √(1 - s ^ 2) *
      ∫ w, f (s • y + √(1 - s ^ 2) • w) * ⟪w, e⟫
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  have h := integral_comp_eq_integral_mul_mehlerKernel hs y
    (fun z ↦ f z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫)
  unfold ornsteinUhlenbeckGradient
  rw [show (fun z ↦ f z * (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫))
    = fun z ↦ f z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ * mehlerKernel s y z from
    funext fun z ↦ by ring, ← h, ← integral_const_mul]
  congr 1
  ext w
  simp only [add_sub_cancel_left, smul_smul, inner_smul_left, conj_trivial]
  rw [show s / (1 - s ^ 2) * √(1 - s ^ 2) = s / √(1 - s ^ 2) by
    rw [div_mul_eq_mul_div, div_eq_div_iff h1.ne' hc.ne', mul_assoc, ← sq, hc2]]
  ring

theorem ornsteinUhlenbeckHessian_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckHessian s f y e = s ^ 2 / (1 - s ^ 2) *
      ∫ w, f (s • y + √(1 - s ^ 2) • w) * (⟪w, e⟫ ^ 2 - 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  have h := integral_comp_eq_integral_mul_mehlerKernel hs y
    (fun z ↦ f z * (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))
  unfold ornsteinUhlenbeckHessian
  rw [show (fun z ↦ f z * (mehlerKernel s y z *
    (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))) =
    fun z ↦ f z * (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)) *
      mehlerKernel s y z from funext fun z ↦ by ring, ← h, ← integral_const_mul]
  congr 1
  ext w
  simp only [add_sub_cancel_left, smul_smul, inner_smul_left, conj_trivial]
  rw [mul_pow, div_mul_eq_mul_div, div_pow, mul_pow, hc2]
  field_simp


theorem abs_ornsteinUhlenbeckHessian_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    |ornsteinUhlenbeckHessian s f y e| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) := by
  have h1 := one_sub_sq_pos hs
  rw [ornsteinUhlenbeckHessian_eq hs, abs_mul, abs_of_nonneg (by positivity), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, e⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have := (memLp_inner_stdGaussian e 2 (by simp)).integrable_sq
    simpa [real_inner_comm] using this
  have h2 : ∫ w, (⟪w, e⟫ ^ 2 + 1) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 := by
    rw [integral_add hsq (integrable_const 1), integral_const]
    have := integral_inner_mul_inner_stdGaussian (E := EuclideanSpace ℝ (Fin n)) e e
    simp only [real_inner_self_eq_norm_sq, he] at this
    simp only [sq, real_inner_comm e] at this ⊢
    simp [this]
    norm_num
  rw [← h2]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun w ↦ abs_nonneg _) (hsq.add (integrable_const 1)) (ae_of_all _ fun w ↦ ?_))
  show |f (s • y + √(1 - s ^ 2) • w) * (⟪w, e⟫ ^ 2 - 1)| ≤ ⟪w, e⟫ ^ 2 + 1
  rw [abs_mul]
  have h3 : |f (s • y + √(1 - s ^ 2) • w)| ≤ 1 := by
    exact hf1 _
  have h4 : |⟪w, e⟫ ^ 2 - 1| ≤ ⟪w, e⟫ ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪w, e⟫]
  calc _ ≤ 1 * (⟪w, e⟫ ^ 2 + 1) := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _


theorem continuousAt_ornsteinUhlenbeck_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ornsteinUhlenbeck q.1 (f) q.2) p := by
  have habs : |p.1| < 1 := abs_lt.2 ⟨hp.1, hp.2⟩
  set ε := (1 - |p.1|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set σ := (1 + |p.1|) / 2
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσ0 : 0 ≤ σ := by simp only [σ]; linarith [abs_nonneg p.1]
  set mσ := 1 - σ ^ 2
  have hmσ : 0 < mσ := by simp only [mσ]; nlinarith
  set R := ‖p.2‖ + 1
  have hev1 : ∀ᶠ q in 𝓝 p, q.1 ∈ Metric.ball p.1 ε :=
    continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds p.1 hε)
  have hev2 : ∀ᶠ q in 𝓝 p, q.2 ∈ Metric.ball p.2 1 :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds p.2 one_pos)
  have hq : ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Metric.ball p.1 ε →
      |q.1| ≤ σ ∧ q.1 ∈ Ioo (-1 : ℝ) 1 ∧ mσ ≤ 1 - q.1 ^ 2 := by
    intro q h
    rw [Metric.mem_ball, Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub q.1 p.1
    have h2 : |q.1| ≤ σ := by simp only [σ, ε] at h ⊢; linarith
    refine ⟨h2, ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩, ?_⟩
    have : q.1 ^ 2 ≤ σ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    simp only [mσ]
    linarith
  have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ornsteinUhlenbeck q.1 (f) q.2)
      =ᶠ[𝓝 p] fun q ↦ ∫ z, f z * mehlerKernel q.1 q.2 z
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [hev1] with q h1
    exact ornsteinUhlenbeck_eq_integral_mehlerKernel (hq q h1).2.1 q.2
  refine ContinuousAt.congr ?_ hev.symm
  set c1 := ((√mσ) ^ n)⁻¹
  refine continuousAt_of_dominated (bound := fun z ↦ c1 * ((1 + ‖z‖) ^ 0 * exp (R / mσ * ‖z‖)))
    (Eventually.of_forall fun q ↦ (hf.mul
      ((continuous_mehlerKernel (n := n) q.1).comp
        (Continuous.prodMk continuous_const continuous_id)).measurable).aestronglyMeasurable) ?_
    ((integrable_mul_exp_norm 0 (R / mσ)).const_mul c1) (ae_of_all _ fun z ↦ ?_)
  · filter_upwards [hev1, hev2] with q h1 h2
    refine ae_of_all _ fun z ↦ ?_
    obtain ⟨_, hqm, hle⟩ := hq q h1
    have hR : ‖q.2‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at h2
      have := norm_sub_norm_le q.2 p.2
      simp only [R]
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |f z| ≤ 1 := by
      exact hf1 _
    rw [abs_of_pos (mehlerKernel_pos hqm q.2 z)]
    have hk := mehlerKernel_le hqm hR z
    have hc : ((√(1 - q.1 ^ 2)) ^ n)⁻¹ ≤ c1 :=
      inv_anti₀ (pow_pos (Real.sqrt_pos.2 hmσ) n)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle) n)
    have he : exp (R / (1 - q.1 ^ 2) * ‖z‖) ≤ exp (R / mσ * ‖z‖) := by
      gcongr
    calc |f z| * mehlerKernel q.1 q.2 z ≤ 1 * (c1 * exp (R / mσ * ‖z‖)) :=
          mul_le_mul hi (hk.trans (mul_le_mul hc he (exp_pos _).le (by positivity)))
            (mehlerKernel_pos hqm q.2 z).le zero_le_one
      _ = _ := by ring
  · exact continuousAt_const.mul (continuousAt_mehlerKernel hp z)

theorem measurable_ornsteinUhlenbeckGradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f)
    (s : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y ↦ ornsteinUhlenbeckGradient s f y e) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.2 * (mehlerKernel s p.1 p.2 * ⟪(s / (1 - s ^ 2)) • (p.2 - s • p.1), e⟫)) :=
    ((hf.comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measurable_ornsteinUhlenbeckHessian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f)
    (s : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y ↦ ornsteinUhlenbeckHessian s f y e) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.2 * (mehlerKernel s p.1 p.2 *
        (⟪(s / (1 - s ^ 2)) • (p.2 - s • p.1), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))) :=
    ((hf.comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measurable_ornsteinUhlenbeckTimeDerivative {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f)
    (s : ℝ) :
    Measurable (fun y ↦ ornsteinUhlenbeckTimeDerivative s f y) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.2 * (mehlerKernel s p.1 p.2 * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪p.2 - s • p.1, p.1⟫ / (1 - s ^ 2) - s * ‖p.2 - s • p.1‖ ^ 2 / (1 - s ^ 2) ^ 2))) :=
    ((hf.comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem integrable_inner_sq_stdGaussian (e : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, e⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have := (memLp_inner_stdGaussian e 2 (by simp)).integrable_sq
  simpa [real_inner_comm] using this

theorem integral_inner_sq_add_one {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∫ w, (⟪w, e⟫ ^ 2 + 1) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 := by
  rw [integral_add (integrable_inner_sq_stdGaussian e) (integrable_const 1), integral_const]
  have := integral_inner_mul_inner_stdGaussian (E := EuclideanSpace ℝ (Fin n)) e e
  simp only [real_inner_self_eq_norm_sq, he] at this
  simp only [sq, real_inner_comm e] at this ⊢
  simp [this]
  norm_num

theorem abs_ornsteinUhlenbeckGradient_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    |ornsteinUhlenbeckGradient s f y e| ≤ |s| / √(1 - s ^ 2) := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  rw [ornsteinUhlenbeckGradient_eq hs, abs_mul, abs_div, abs_of_pos hc]
  refine mul_le_of_le_one_right (by positivity) ?_
  have hsq := integrable_inner_sq_stdGaussian e
  calc |∫ w, f (s • y + √(1 - s ^ 2) • w) * ⟪w, e⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n))|
      ≤ ∫ w, (⟪w, e⟫ ^ 2 + 1) / 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (ae_of_all _ fun w ↦ abs_nonneg _) ((hsq.add (integrable_const 1)).div_const 2)
          (ae_of_all _ fun w ↦ ?_))
        show |f (s • y + √(1 - s ^ 2) • w) * ⟪w, e⟫| ≤ (⟪w, e⟫ ^ 2 + 1) / 2
        rw [abs_mul]
        have h2 := hf1 (s • y + √(1 - s ^ 2) • w)
        have h3 := abs_nonneg (f (s • y + √(1 - s ^ 2) • w))
        have h4 := abs_nonneg ⟪w, e⟫
        nlinarith [sq_abs ⟪w, e⟫, sq_nonneg (|⟪w, e⟫| - 1)]
    _ = 1 := by
        rw [integral_div, integral_inner_sq_add_one he]
        norm_num

theorem abs_ornsteinUhlenbeckTimeDerivative_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeckTimeDerivative s f y| ≤
      n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hc := Real.sqrt_pos.2 h1
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have heq := ornsteinUhlenbeckTimeDerivative_eq hf hf1 hs' y
  have hg : ∀ i, |ornsteinUhlenbeckGradient s f y (b i)| ≤ s / √(1 - s ^ 2) := by
    intro i
    have := abs_ornsteinUhlenbeckGradient_le hf1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at this
  have hh : ∀ i, |ornsteinUhlenbeckHessian s f y (b i)| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) :=
    fun i ↦ abs_ornsteinUhlenbeckHessian_le hf1 hs' y (b.orthonormal.1 i)
  have hb : ∀ i, |⟪b i, y⟫| ≤ ‖y‖ := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
  have hsum : |s * ornsteinUhlenbeckTimeDerivative s f y| ≤
      n * (‖y‖ * (s / √(1 - s ^ 2))) + n * (2 * (s ^ 2 / (1 - s ^ 2))) := by
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.univ, |⟪b i, y⟫ * ornsteinUhlenbeckGradient s f y (b i)| ≤
          ‖y‖ * (s / √(1 - s ^ 2)) := by
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hb i) (hg i) (abs_nonneg _) (norm_nonneg _)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ hh i).trans ?_
      simp
  rw [abs_mul, abs_of_pos hs.1] at hsum
  rw [← mul_le_mul_iff_of_pos_left hs.1]
  calc s * |ornsteinUhlenbeckTimeDerivative s f y| ≤
      n * (‖y‖ * (s / √(1 - s ^ 2))) + n * (2 * (s ^ 2 / (1 - s ^ 2))) := hsum
    _ = s * (n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2)) := by ring

end B0124
