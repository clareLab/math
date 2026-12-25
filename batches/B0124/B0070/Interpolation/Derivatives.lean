module

public import B0070.Interpolation.Kernel
public import B0070.OrnsteinUhlenbeck.Basic
public import B0070.Gaussian.Bathtub
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def gradientOrnsteinUhlenbeck (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, A.indicator 1 z * (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫)
    ∂γ[n]

noncomputable def hessianOrnsteinUhlenbeck (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, A.indicator 1 z * (mehlerKernel s y z *
    (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))
    ∂γ[n]

noncomputable def timeDerivativeOrnsteinUhlenbeck (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, A.indicator 1 z * (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) +
    ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2))
    ∂γ[n]

theorem continuous_mehlerKernel (s : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel s p.1 p.2) := by
  unfold mehlerKernel
  fun_prop

theorem abs_indicator_one_le (A : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z| ≤ 1 := by
  by_cases hz : z ∈ A <;> simp [hz]

theorem measurable_indicator_mul {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k) :
    Measurable (fun z ↦ A.indicator 1 z * k z) :=
  (measurable_one.indicator hA).mul hk

theorem integrable_indicator_mul {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k) {C β : ℝ} {m : ℕ}
    (hb : ∀ z, |k z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖))) :
    Integrable (fun z ↦ A.indicator 1 z * k z) (γ[n]) := by
  refine ((integrable_mul_exp_norm m β).const_mul C).mono'
    (measurable_indicator_mul hA hk).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_indicator_one_le A z
  calc |A.indicator 1 z| * |k z| ≤ 1 * |k z| := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hb z

theorem hasDerivAt_integral_indicator_mul {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {k k' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ ε C β : ℝ} {m : ℕ}
    (hε : 0 < ε) (hk : ∀ θ, Measurable (k θ)) (hk' : Measurable (k' θ₀))
    (hb0 : ∀ z, |k θ₀ z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (hb : ∀ θ ∈ Metric.ball θ₀ ε, ∀ z, |k' θ z| ≤ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (hd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ z, HasDerivAt (fun θ ↦ k θ z) (k' θ z) θ) :
    HasDerivAt (fun θ ↦ ∫ z, A.indicator 1 z * k θ z ∂γ[n])
      (∫ z, A.indicator 1 z * k' θ₀ z ∂γ[n]) θ₀ := by
  have hind := abs_indicator_one_le A
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ₀ hε)
    (Eventually.of_forall fun θ ↦ (measurable_indicator_mul hA (hk θ)).aestronglyMeasurable)
    (integrable_indicator_mul hA (hk θ₀) hb0)
    (measurable_indicator_mul hA hk').aestronglyMeasurable
    (bound := fun z ↦ C * ((1 + ‖z‖) ^ m * exp (β * ‖z‖)))
    (ae_of_all _ fun z θ hθ ↦ ?_) ((integrable_mul_exp_norm m β).const_mul C)
    (ae_of_all _ fun z θ hθ ↦ ((hd θ hθ z).const_mul _))).2
  rw [Real.norm_eq_abs, abs_mul]
  calc |A.indicator 1 z| * |k' θ z| ≤ 1 * |k' θ z| := by gcongr; exact hind z
    _ ≤ _ := by rw [one_mul]; exact hb θ hθ z

theorem ornsteinUhlenbeck_indicator_eq {A : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (A.indicator 1) y =
      ∫ z, A.indicator 1 z * mehlerKernel s y z ∂γ[n] :=
  integral_comp_eq_integral_mul_mehlerKernel hs y _

theorem norm_smul_sub_smul_le {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖(s / (1 - s ^ 2)) • (z - s • y)‖ ≤ (1 - s ^ 2)⁻¹ * (‖z‖ + ‖y‖) := by
  have h1 := one_sub_sq_pos hs
  have hs1 : |s| ≤ 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h1, div_eq_mul_inv, mul_comm |s|,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h1.le)
  calc |s| * ‖z - s • y‖ ≤ 1 * (‖z‖ + |s| * ‖y‖) := by
        gcongr
        calc ‖z - s • y‖ ≤ ‖z‖ + ‖s • y‖ := norm_sub_le _ _
          _ = ‖z‖ + |s| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖z‖ + ‖y‖ := by
        rw [one_mul]
        have := norm_nonneg y
        nlinarith

theorem hasDerivAt_ornsteinUhlenbeck_line {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun θ : ℝ ↦ ornsteinUhlenbeck s (A.indicator 1) (y + θ • e))
      (gradientOrnsteinUhlenbeck s A y e) 0 := by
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
  simp_rw [ornsteinUhlenbeck_indicator_eq hs]
  have key := hasDerivAt_integral_indicator_mul (A := A) hA (θ₀ := 0) (ε := 1)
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
  · simpa [gradientOrnsteinUhlenbeck] using key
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

theorem hasDerivAt_gradientOrnsteinUhlenbeck_line {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    HasDerivAt (fun θ : ℝ ↦ gradientOrnsteinUhlenbeck s A (y + θ • e) e)
      (hessianOrnsteinUhlenbeck s A y e) 0 := by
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
  have key := hasDerivAt_integral_indicator_mul (A := A) hA (θ₀ := 0) (ε := 1)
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
  · simpa [gradientOrnsteinUhlenbeck, hessianOrnsteinUhlenbeck] using key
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

theorem abs_logDeriv_mehlerKernel_le {s M : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hM : (1 - s ^ 2)⁻¹ ≤ M)
    (y z : EuclideanSpace ℝ (Fin n)) :
    |(n : ℝ) * s / (1 - s ^ 2) + ⟪z - s • y, y⟫ / (1 - s ^ 2) -
      s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2| ≤
      ((n : ℝ) + 2) * M ^ 2 * (1 + ‖y‖) ^ 2 * (1 + ‖z‖) ^ 2 := by
  have h1 := one_sub_sq_pos hs
  have hs1 : |s| ≤ 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
  have hinv : 1 ≤ (1 - s ^ 2)⁻¹ := one_le_inv₀ h1 |>.2 (by nlinarith)
  have hM1 : 1 ≤ M := hinv.trans hM
  have hy := norm_nonneg y
  have hz := norm_nonneg z
  have hzy : ‖z - s • y‖ ≤ ‖z‖ + ‖y‖ := by
    calc ‖z - s • y‖ ≤ ‖z‖ + ‖s • y‖ := norm_sub_le _ _
      _ = ‖z‖ + |s| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖ + 1 * ‖y‖ := by gcongr
      _ = ‖z‖ + ‖y‖ := by ring
  set Y := 1 + ‖y‖
  set a := 1 + ‖z‖
  have hY : 1 ≤ Y := by simp only [Y]; linarith
  have ha : 1 ≤ a := by simp only [a]; linarith
  have hza : ‖z‖ + ‖y‖ ≤ Y * a := by simp only [Y, a]; nlinarith
  have t1 : |(n : ℝ) * s / (1 - s ^ 2)| ≤ n * M := by
    rw [abs_div, abs_of_pos h1, abs_mul, Nat.abs_cast, div_eq_mul_inv]
    have : (n : ℝ) * |s| ≤ n * 1 := by gcongr
    calc (n : ℝ) * |s| * (1 - s ^ 2)⁻¹ ≤ n * 1 * M := by gcongr
      _ = n * M := by ring
  have t2 : |⟪z - s • y, y⟫ / (1 - s ^ 2)| ≤ Y * a * Y * M := by
    rw [abs_div, abs_of_pos h1, div_eq_mul_inv]
    have : |⟪z - s • y, y⟫| ≤ Y * a * Y := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖y‖ ≤ Y := by simp only [Y]; linarith
      calc ‖z - s • y‖ * ‖y‖ ≤ (Y * a) * Y := by gcongr; exact hzy.trans hza
        _ = _ := by ring
    calc |⟪z - s • y, y⟫| * (1 - s ^ 2)⁻¹ ≤ (Y * a * Y) * M := by gcongr
      _ = _ := by ring
  have t3 : |s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2| ≤ (Y * a) ^ 2 * M ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 - s ^ 2) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z - s • y‖ ^ 2), div_eq_mul_inv, ← inv_pow]
    have h3 : ‖z - s • y‖ ^ 2 ≤ (Y * a) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hzy.trans hza) 2
    have h4 : ((1 - s ^ 2)⁻¹) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
    calc |s| * ‖z - s • y‖ ^ 2 * ((1 - s ^ 2)⁻¹) ^ 2 ≤ 1 * (Y * a) ^ 2 * M ^ 2 := by gcongr
      _ = _ := by ring
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ |(n : ℝ) * s / (1 - s ^ 2)| + |⟪z - s • y, y⟫ / (1 - s ^ 2)| +
        |s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ n * M + Y * a * Y * M + (Y * a) ^ 2 * M ^ 2 := by gcongr
    _ ≤ ((n : ℝ) + 2) * M ^ 2 * Y ^ 2 * a ^ 2 := by
        have e1 : M ≤ M ^ 2 := by nlinarith
        have e2 : 1 ≤ Y ^ 2 * a ^ 2 := by
          have : 1 ≤ Y * a := by nlinarith
          nlinarith
        have e3 : (n : ℝ) * M ≤ n * (M ^ 2 * (Y ^ 2 * a ^ 2)) := by
          gcongr
          nlinarith
        have e4 : Y * a * Y * M ≤ M ^ 2 * Y ^ 2 * a ^ 2 := by
          have : Y * a * Y * M = M * (Y ^ 2 * a) := by ring
          rw [this]
          have : Y ^ 2 * a ≤ Y ^ 2 * a ^ 2 := by
            have : 0 ≤ Y ^ 2 := by positivity
            nlinarith
          calc M * (Y ^ 2 * a) ≤ M ^ 2 * (Y ^ 2 * a ^ 2) := by
                gcongr
          _ = _ := by ring
        nlinarith

theorem hasDerivAt_ornsteinUhlenbeck_time {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ ornsteinUhlenbeck s (A.indicator 1) y)
      (timeDerivativeOrnsteinUhlenbeck s₀ A y) s₀ := by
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
  have hev : (fun s ↦ ornsteinUhlenbeck s (A.indicator 1) y) =ᶠ[𝓝 s₀]
      fun s ↦ ∫ z, A.indicator 1 z * mehlerKernel s y z
        ∂γ[n] := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    exact ornsteinUhlenbeck_indicator_eq (hmem s hs) y
  have key := hasDerivAt_integral_indicator_mul (A := A) hA (θ₀ := s₀) (ε := ε)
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

end B0070
