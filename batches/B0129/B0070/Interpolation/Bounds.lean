module

public import B0070.Interpolation.Derivatives

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integrable_indicator_mehlerKernel_mul {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k) {C : ℝ} {m : ℕ}
    (hb : ∀ z, |k z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun z ↦ A.indicator 1 z * (mehlerKernel s y z * k z))
      (γ[n]) := by
  have hm : Measurable (fun z ↦ mehlerKernel s y z * k z) :=
    (((continuous_mehlerKernel (n := n) s).comp
      (Continuous.prodMk continuous_const continuous_id)).measurable).mul hk
  refine integrable_indicator_mul hA hm (C := ((√(1 - s ^ 2)) ^ n)⁻¹ * C)
    (β := ‖y‖ / (1 - s ^ 2)) (m := m) fun z ↦ ?_
  rw [abs_mul, abs_of_pos (mehlerKernel_pos hs y z)]
  have h1 := mehlerKernel_le hs (le_refl ‖y‖) z
  calc mehlerKernel s y z * |k z| ≤ (((√(1 - s ^ 2)) ^ n)⁻¹ * exp (‖y‖ / (1 - s ^ 2) * ‖z‖)) *
      (C * (1 + ‖z‖) ^ m) := mul_le_mul h1 (hb z) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem abs_inner_smul_sub_smul_le {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y z e : EuclideanSpace ℝ (Fin n)) :
    |⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫| ≤
      ((1 - s ^ 2)⁻¹ * (1 + ‖y‖) * ‖e‖) * (1 + ‖z‖) ^ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := norm_smul_sub_smul_le hs y z
  have h1 := one_sub_sq_pos hs
  have : ‖z‖ + ‖y‖ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg y, norm_nonneg z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]
  calc ‖(s / (1 - s ^ 2)) • (z - s • y)‖ * ‖e‖ ≤ ((1 - s ^ 2)⁻¹ * ((1 + ‖y‖) * (1 + ‖z‖))) *
      ‖e‖ := by gcongr; exact h.trans (by gcongr)
    _ = _ := by ring

theorem integrable_gradient_integrand {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ A.indicator 1 z *
      (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫))
      (γ[n]) :=
  integrable_indicator_mehlerKernel_mul hA hs y (by fun_prop)
    (abs_inner_smul_sub_smul_le hs y · e)

theorem integrable_hessian_integrand {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ A.indicator 1 z * (mehlerKernel s y z *
      (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2))))
      (γ[n]) := by
  set D := (1 - s ^ 2)⁻¹ * (1 + ‖y‖) * ‖e‖
  have hD : 0 ≤ D := by have := one_sub_sq_pos hs; positivity
  refine integrable_indicator_mehlerKernel_mul hA hs y (by fun_prop)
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

theorem mul_timeDerivativeOrnsteinUhlenbeck_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    s * timeDerivativeOrnsteinUhlenbeck s A y =
      ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫ *
          gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) -
        ∑ i, hessianOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  unfold timeDerivativeOrnsteinUhlenbeck gradientOrnsteinUhlenbeck hessianOrnsteinUhlenbeck
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (integrable_gradient_integrand hA hs y (b i)).const_mul _,
    ← integral_finsetSum _ fun i _ ↦ integrable_hessian_integrand hA hs y (b i),
    ← integral_sub (integrable_finsetSum _ fun i _ ↦
      (integrable_gradient_integrand hA hs y (b i)).const_mul _)
      (integrable_finsetSum _ fun i _ ↦ integrable_hessian_integrand hA hs y (b i))]
  congr 1
  ext z
  have h := mul_logDeriv_mehlerKernel_eq_sum s hs y z
  calc s * (A.indicator 1 z * (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)))
      = A.indicator 1 z * mehlerKernel s y z * (s * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪z - s • y, y⟫ / (1 - s ^ 2) - s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)) := by ring
    _ = _ := by
      rw [h, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

theorem gradientOrnsteinUhlenbeck_eq {A : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    gradientOrnsteinUhlenbeck s A y e = s / √(1 - s ^ 2) *
      ∫ w, A.indicator 1 (s • y + √(1 - s ^ 2) • w) * ⟪w, e⟫
        ∂γ[n] := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  have h := integral_comp_eq_integral_mul_mehlerKernel hs y
    (fun z ↦ A.indicator 1 z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫)
  unfold gradientOrnsteinUhlenbeck
  rw [show (fun z ↦ A.indicator 1 z * (mehlerKernel s y z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫))
    = fun z ↦ A.indicator 1 z * ⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ * mehlerKernel s y z from
    funext fun z ↦ by ring, ← h, ← integral_const_mul]
  congr 1
  ext w
  simp only [add_sub_cancel_left, smul_smul, inner_smul_left, conj_trivial]
  rw [show s / (1 - s ^ 2) * √(1 - s ^ 2) = s / √(1 - s ^ 2) by
    rw [div_mul_eq_mul_div, div_eq_div_iff h1.ne' hc.ne', mul_assoc, ← sq, hc2]]
  ring

theorem hessianOrnsteinUhlenbeck_eq {A : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y e : EuclideanSpace ℝ (Fin n)) :
    hessianOrnsteinUhlenbeck s A y e = s ^ 2 / (1 - s ^ 2) *
      ∫ w, A.indicator 1 (s • y + √(1 - s ^ 2) • w) * (⟪w, e⟫ ^ 2 - 1)
        ∂γ[n] := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  have h := integral_comp_eq_integral_mul_mehlerKernel hs y
    (fun z ↦ A.indicator 1 z * (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))
  unfold hessianOrnsteinUhlenbeck
  rw [show (fun z ↦ A.indicator 1 z * (mehlerKernel s y z *
    (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))) =
    fun z ↦ A.indicator 1 z * (⟪(s / (1 - s ^ 2)) • (z - s • y), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)) *
      mehlerKernel s y z from funext fun z ↦ by ring, ← h, ← integral_const_mul]
  congr 1
  ext w
  simp only [add_sub_cancel_left, smul_smul, inner_smul_left, conj_trivial]
  rw [mul_pow, div_mul_eq_mul_div, div_pow, mul_pow, hc2]
  field_simp

theorem ornsteinUhlenbeck_indicator_eq_measureReal {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (A.indicator 1) y = (γ[n]).real
      {w | s • y + √(1 - s ^ 2) • w ∈ A} := by
  have hm : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | s • y + √(1 - s ^ 2) • w ∈ A} :=
    hA.preimage (by fun_prop)
  rw [← integral_indicator_one hm]
  rfl

theorem integral_indicator_comp_mul_inner {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) (y e : EuclideanSpace ℝ (Fin n)) :
    ∫ w, A.indicator 1 (s • y + √(1 - s ^ 2) • w) * ⟪w, e⟫
        ∂γ[n] =
      ⟪∫ w in {w | s • y + √(1 - s ^ 2) • w ∈ A}, w ∂γ[n],
        e⟫ := by
  have hm : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | s • y + √(1 - s ^ 2) • w ∈ A} :=
    hA.preimage (by fun_prop)
  rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) (f := fun w ↦ w)
    IsGaussian.integrable_id.integrableOn, ← integral_indicator hm]
  congr 1
  ext w
  by_cases hw : s • y + √(1 - s ^ 2) • w ∈ A
  · simp [indicator, hw, real_inner_comm]
  · simp [indicator, hw]

theorem sum_sq_gradientOrnsteinUhlenbeck_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    (hu : ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1) :
    ∑ i, gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2 ≤
      s ^ 2 / (1 - s ^ 2) * phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) ^ 2 := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  set B := {w : EuclideanSpace ℝ (Fin n) | s • y + √(1 - s ^ 2) • w ∈ A}
  have hm : MeasurableSet B := hA.preimage (by fun_prop)
  set v := ∫ w in B, w ∂γ[n]
  have hq : (γ[n]).real B ∈ Ioo 0 1 := by
    rwa [← ornsteinUhlenbeck_indicator_eq_measureReal hA]
  have hv := norm_setIntegral_id_le hm hq
  rw [← ornsteinUhlenbeck_indicator_eq_measureReal hA] at hv
  simp_rw [gradientOrnsteinUhlenbeck_eq hs, integral_indicator_comp_mul_inner hA, mul_pow,
    ← Finset.mul_sum]
  rw [OrthonormalBasis.sum_sq_inner_left, div_pow, hc2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem abs_hessianOrnsteinUhlenbeck_le {A : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    |hessianOrnsteinUhlenbeck s A y e| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) := by
  have h1 := one_sub_sq_pos hs
  rw [hessianOrnsteinUhlenbeck_eq hs, abs_mul, abs_of_nonneg (by positivity), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, e⟫ ^ 2)
      (γ[n]) := by
    have := (memLp_inner_stdGaussian e 2 (by simp)).integrable_sq
    simpa [real_inner_comm] using this
  have h2 : ∫ w, (⟪w, e⟫ ^ 2 + 1) ∂γ[n] = 2 := by
    rw [integral_add hsq (integrable_const 1), integral_const]
    have := integral_inner_mul_inner_stdGaussian (E := EuclideanSpace ℝ (Fin n)) e e
    simp only [real_inner_self_eq_norm_sq, he] at this
    simp only [sq, real_inner_comm e] at this ⊢
    simp [this]
    norm_num
  rw [← h2]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun w ↦ abs_nonneg _) (hsq.add (integrable_const 1)) (ae_of_all _ fun w ↦ ?_))
  show |A.indicator 1 (s • y + √(1 - s ^ 2) • w) * (⟪w, e⟫ ^ 2 - 1)| ≤ ⟪w, e⟫ ^ 2 + 1
  rw [abs_mul]
  have h3 : |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (s • y + √(1 - s ^ 2) • w)| ≤ 1 := by
    by_cases hw : s • y + √(1 - s ^ 2) • w ∈ A <;> simp [hw]
  have h4 : |⟪w, e⟫ ^ 2 - 1| ≤ ⟪w, e⟫ ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪w, e⟫]
  calc _ ≤ 1 * (⟪w, e⟫ ^ 2 + 1) := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem ornsteinUhlenbeck_indicator_pos {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    0 < ornsteinUhlenbeck s (A.indicator 1) y := by
  rw [ornsteinUhlenbeck_indicator_eq hs]
  have hnn : 0 ≤ fun z ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z * mehlerKernel s y z :=
    fun z ↦ mul_nonneg (by by_cases hz : z ∈ A <;> simp [hz]) (mehlerKernel_pos hs y z).le
  have hint : Integrable (fun z ↦ A.indicator 1 z * mehlerKernel s y z)
      (γ[n]) := by
    have := integrable_indicator_mehlerKernel_mul hA hs y (k := fun _ ↦ 1) measurable_const
      (C := 1) (m := 0) (fun z ↦ by simp)
    simpa using this
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun z ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z *
      mehlerKernel s y z) = A := by
    ext z
    by_cases hz : z ∈ A <;> simp [hz, (mehlerKernel_pos hs y z).ne']
  rw [hsupp]
  exact pos_iff_ne_zero.2 fun h ↦ by simp [measureReal_def, h] at hA0

theorem ornsteinUhlenbeck_indicator_mem_Ioo {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1 := by
  refine ⟨ornsteinUhlenbeck_indicator_pos hA hA0 hs y, ?_⟩
  have hc : 0 < (γ[n]).real Aᶜ := by
    rw [measureReal_compl hA, probReal_univ]
    linarith
  have h2 := ornsteinUhlenbeck_indicator_pos hA.compl hc hs y
  have h3 := ornsteinUhlenbeck_add (linearGrowth_indicator hA) (linearGrowth_indicator hA.compl)
    s y
  have h4 : (fun z ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z + Aᶜ.indicator 1 z) =
      fun _ ↦ 1 := by
    ext z
    rw [indicator_self_add_compl_apply]
    rfl
  rw [h4, ornsteinUhlenbeck_const] at h3
  linarith

theorem continuousAt_mehlerKernel {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p.1 ∈ Ioo (-1 : ℝ) 1) (z : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ mehlerKernel q.1 q.2 z) p := by
  have h1 := one_sub_sq_pos hp
  have hc := Real.sqrt_pos.2 h1
  unfold mehlerKernel
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.inv₀ (by fun_prop) (pow_pos hc n).ne'
  · refine ContinuousAt.rexp (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))

theorem continuousAt_ornsteinUhlenbeck_indicator {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ornsteinUhlenbeck q.1 (A.indicator 1) q.2) p := by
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
  have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ornsteinUhlenbeck q.1 (A.indicator 1) q.2)
      =ᶠ[𝓝 p] fun q ↦ ∫ z, A.indicator 1 z * mehlerKernel q.1 q.2 z
        ∂γ[n] := by
    filter_upwards [hev1] with q h1
    exact ornsteinUhlenbeck_indicator_eq (hq q h1).2.1 q.2
  refine ContinuousAt.congr ?_ hev.symm
  set c1 := ((√mσ) ^ n)⁻¹
  refine continuousAt_of_dominated (bound := fun z ↦ c1 * ((1 + ‖z‖) ^ 0 * exp (R / mσ * ‖z‖)))
    (Eventually.of_forall fun q ↦ (measurable_indicator_mul hA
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
    have hi := abs_indicator_one_le A z
    rw [abs_of_pos (mehlerKernel_pos hqm q.2 z)]
    have hk := mehlerKernel_le hqm hR z
    have hc : ((√(1 - q.1 ^ 2)) ^ n)⁻¹ ≤ c1 :=
      inv_anti₀ (pow_pos (Real.sqrt_pos.2 hmσ) n)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle) n)
    have he : exp (R / (1 - q.1 ^ 2) * ‖z‖) ≤ exp (R / mσ * ‖z‖) := by
      gcongr
    calc |A.indicator 1 z| * mehlerKernel q.1 q.2 z ≤ 1 * (c1 * exp (R / mσ * ‖z‖)) :=
          mul_le_mul hi (hk.trans (mul_le_mul hc he (exp_pos _).le (by positivity)))
            (mehlerKernel_pos hqm q.2 z).le zero_le_one
      _ = _ := by ring
  · exact continuousAt_const.mul (continuousAt_mehlerKernel hp z)

theorem measurable_gradientOrnsteinUhlenbeck {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y ↦ gradientOrnsteinUhlenbeck s A y e) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      A.indicator 1 p.2 * (mehlerKernel s p.1 p.2 * ⟪(s / (1 - s ^ 2)) • (p.2 - s • p.1), e⟫)) :=
    (((measurable_one.indicator hA).comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measurable_hessianOrnsteinUhlenbeck {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y ↦ hessianOrnsteinUhlenbeck s A y e) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      A.indicator 1 p.2 * (mehlerKernel s p.1 p.2 *
        (⟪(s / (1 - s ^ 2)) • (p.2 - s • p.1), e⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)))) :=
    (((measurable_one.indicator hA).comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measurable_timeDerivativeOrnsteinUhlenbeck {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) :
    Measurable (fun y ↦ timeDerivativeOrnsteinUhlenbeck s A y) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      A.indicator 1 p.2 * (mehlerKernel s p.1 p.2 * ((n : ℝ) * s / (1 - s ^ 2) +
        ⟪p.2 - s • p.1, p.1⟫ / (1 - s ^ 2) - s * ‖p.2 - s • p.1‖ ^ 2 / (1 - s ^ 2) ^ 2))) :=
    (((measurable_one.indicator hA).comp measurable_snd).mul
      ((continuous_mehlerKernel s).measurable.mul (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

end B0070
