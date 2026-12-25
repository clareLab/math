module

public import B0124.Gaussian.Threshold
public import B0124.Gaussian.Projection
public import B0070.Gaussian.Bathtub
public import B0070.OrnsteinUhlenbeck.HalfSpace

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem gaussianReal_real_Ioi (z : ℝ) :
    (gaussianReal 0 1).real (Ioi z) = 1 - B0070.normalCdf z := by
  rw [B0070.gaussianReal_real_eq_setIntegral measurableSet_Ioi, B0070.integral_Ioi_phi]

theorem mul_phi_div_le_gaussianTail {t : ℝ} (ht : 0 ≤ t) :
    t * phi t / (1 + t ^ 2) ≤ gaussianTail t := by
  have h := nonneg_of_hasDerivAt_nonpos (g := fun x ↦ gaussianTail x - x * phi x / (1 + x ^ 2))
    (g' := fun x ↦ -(2 * phi x / (1 + x ^ 2) ^ 2)) (a := 0) (fun x _ ↦ ?_) (fun x _ ↦ ?_) ?_ t ht
  · have h2 : 0 ≤ gaussianTail t - t * phi t / (1 + t ^ 2) := h
    linarith
  · have hx' : (1 + x ^ 2) ≠ 0 := by positivity
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h1 := (hasDerivAt_gaussianTail x).sub
      (((hasDerivAt_id' x).mul (hasDerivAt_phi x)).div (hp.const_add 1) hx')
    convert h1 using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  · have := phi_pos x
    have : 0 ≤ 2 * phi x / (1 + x ^ 2) ^ 2 := by positivity
    linarith
  · have h1 : Tendsto (fun x : ℝ ↦ x * phi x / (1 + x ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_phi_atTop ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with x hx
        have := phi_pos x
        positivity
      · filter_upwards [eventually_ge_atTop 0] with x hx
        have h0 := phi_pos x
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg h0.le (sq_nonneg (x - 1 / 2))]
    simpa using tendsto_gaussianTail_atTop.sub h1

theorem phi_le_add_inv_mul_gaussianTail {t : ℝ} (ht : 0 < t) :
    phi t ≤ (t + t⁻¹) * gaussianTail t := by
  have h := mul_phi_div_le_gaussianTail ht.le
  rw [div_le_iff₀ (by positivity)] at h
  have e : (t + t⁻¹) * gaussianTail t = gaussianTail t * (1 + t ^ 2) / t := by
    field_simp
    ring
  rw [e, le_div_iff₀ ht]
  linarith

theorem le_of_gaussianTail_le {c t : ℝ} (h : gaussianTail t ≤ gaussianTail c) : c ≤ t := by
  by_contra hct
  have h1 : B0070.normalCdf t < B0070.normalCdf c := B0070.strictMono_normalCdf (not_le.1 hct)
  have e1 : gaussianTail t = 1 - B0070.normalCdf t := gaussianReal_real_Ioi t
  have e2 : gaussianTail c = 1 - B0070.normalCdf c := gaussianReal_real_Ioi c
  linarith

theorem noiseStability_halfSpace_le {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ} (hb : 1 ≤ b) :
    noiseStability ρ (halfSpace u b) ≤ 2 * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) := by
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, by linarith⟩
  have hσ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ : 0 < 1 + ρ := by linarith
  set σ := √(1 - ρ ^ 2) with hσdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσ2
  have hσsq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hσ2.le
  set x₀ := (1 - ρ) * b / σ with hx₀def
  have hσle : σ ≤ 1 - ρ := by
    rw [hσdef]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hb0 : 0 < b := by linarith
  have hx₀b : b ≤ x₀ := by
    rw [hx₀def, le_div_iff₀ hσ0]
    nlinarith
  have hx₀0 : 0 < x₀ := lt_of_lt_of_le hb0 hx₀b
  set H := halfSpace u b
  have hH : MeasurableSet H := B0070.measurableSet_halfSpace u b
  have hpt : ∀ x, H.indicator 1 x * ornsteinUhlenbeck ρ (H.indicator 1) x ≤
      H.indicator (fun _ ↦ gaussianTail x₀) x := by
    intro x
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul,
        B0070.ornsteinUhlenbeck_indicator_halfSpace hu b hρ x]
      have hx' : b ≤ ⟪u, x⟫ := hx
      have e1 : gaussianTail x₀ = 1 - B0070.normalCdf x₀ := gaussianReal_real_Ioi x₀
      rw [e1, ← B0070.normalCdf_neg]
      refine B0070.strictMono_normalCdf.monotone ?_
      rw [div_le_iff₀ hσ0]
      have e2 : -x₀ * σ = -((1 - ρ) * b) := by
        rw [hx₀def]
        field_simp
      rw [e2]
      nlinarith
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have h1 : noiseStability ρ H ≤ gaussianTail x₀ * gaussianTail b := by
    unfold noiseStability
    calc ∫ x, H.indicator 1 x * ornsteinUhlenbeck ρ (H.indicator 1) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ≤ ∫ x, H.indicator (fun _ ↦ gaussianTail x₀) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg
            (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
            (B0070.ornsteinUhlenbeck_indicator_mem_Icc hH ρ x).1)
            ((integrable_const _).indicator hH) (ae_of_all _ hpt)
      _ = gaussianTail x₀ * gaussianTail b := by
          rw [integral_indicator hH, setIntegral_const, smul_eq_mul,
            B0070.stdGaussian_real_halfSpace hu, mul_comm]
          congr 1
          exact (gaussianReal_real_Ioi b).symm
  have hx₀sq : x₀ ^ 2 = (1 - ρ) * b ^ 2 / (1 + ρ) := by
    rw [hx₀def, div_pow, hσsq]
    field_simp
    ring
  have hexp : (b ^ 2 - x₀ ^ 2) / 2 = ρ / (1 + ρ) * b ^ 2 := by
    rw [hx₀sq]
    field_simp
    ring
  have h2 : gaussianTail x₀ ≤ 2 * gaussianTail b * exp (ρ / (1 + ρ) * b ^ 2) := by
    have h3 := gaussianTail_le_phi_div hx₀0
    rw [phi_eq_mul_exp b x₀, hexp] at h3
    have h4 := phi_le_mul_gaussianTail hb0.le
    have hE := exp_pos (ρ / (1 + ρ) * b ^ 2)
    have hG := gaussianTail_pos b
    refine h3.trans ?_
    rw [div_le_iff₀ hx₀0]
    have h5 : phi b ≤ 2 * b * gaussianTail b := by nlinarith
    calc phi b * exp (ρ / (1 + ρ) * b ^ 2) ≤ 2 * b * gaussianTail b * exp (ρ / (1 + ρ) * b ^ 2) :=
          mul_le_mul_of_nonneg_right h5 hE.le
      _ ≤ 2 * gaussianTail b * exp (ρ / (1 + ρ) * b ^ 2) * x₀ := by
          have := mul_le_mul_of_nonneg_left hx₀b (by positivity :
            (0 : ℝ) ≤ 2 * gaussianTail b * exp (ρ / (1 + ρ) * b ^ 2))
          nlinarith
  calc noiseStability ρ H ≤ gaussianTail x₀ * gaussianTail b := h1
    _ ≤ 2 * gaussianTail b * exp (ρ / (1 + ρ) * b ^ 2) * gaussianTail b :=
        mul_le_mul_of_nonneg_right h2 (gaussianTail_nonneg b)
    _ = 2 * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) := by ring

theorem mul_phi_sub_le {b₀ θ t : ℝ} (hb₀ : 1 ≤ b₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (ht : θ * b₀ ≤ t) :
    b₀ * (phi t - gaussianTail t * b₀) ≤
      -(gaussianTail t * log (gaussianTail t / gaussianTail b₀)) +
        gaussianTail t * (log (2 / θ) + θ⁻¹) := by
  have hb0 : 0 < b₀ := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set G := gaussianTail t with hGdef
  have hG : 0 < G := gaussianTail_pos t
  have hG₀ : 0 < gaussianTail b₀ := gaussianTail_pos b₀
  have hM := phi_le_add_inv_mul_gaussianTail ht0
  have hbt : b₀ / t ≤ θ⁻¹ := by
    rw [div_le_iff₀ ht0, ← div_eq_inv_mul, le_div_iff₀ hθ]
    linarith
  have h2θ : 1 ≤ 2 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have key : b₀ * (t - b₀) ≤ -log (G / gaussianTail b₀) + log (2 / θ) := by
    have hl2 : 0 ≤ log (2 / θ) := log_nonneg h2θ
    rcases le_or_gt b₀ t with h | h
    · have h1 := gaussianTail_add_le (x := b₀) (y := t - b₀) (by linarith)
      rw [add_sub_cancel] at h1
      have h2 : G / gaussianTail b₀ ≤ exp (-(b₀ * (t - b₀))) := by
        rw [div_le_iff₀ hG₀]
        exact h1
      have h3 := log_le_log (div_pos hG hG₀) h2
      rw [log_exp] at h3
      linarith
    · have h1 := gaussianTail_le_phi_div ht0
      have h2 := phi_div_one_add_le_gaussianTail hb0.le
      have hpt : phi t = phi b₀ * exp ((b₀ ^ 2 - t ^ 2) / 2) := phi_eq_mul_exp b₀ t
      have hE := exp_pos ((b₀ ^ 2 - t ^ 2) / 2)
      have hφ := phi_pos b₀
      have hq : θ * (1 + b₀) ≤ 2 * t := by nlinarith
      have h3 : G / gaussianTail b₀ ≤ exp ((b₀ ^ 2 - t ^ 2) / 2) * (2 / θ) := by
        rw [div_le_iff₀ hG₀]
        calc G ≤ phi t / t := h1
          _ = phi b₀ * exp ((b₀ ^ 2 - t ^ 2) / 2) / t := by rw [hpt]
          _ ≤ exp ((b₀ ^ 2 - t ^ 2) / 2) * (2 / θ) * (phi b₀ / (1 + b₀)) := by
              rw [div_le_iff₀ ht0]
              have e : exp ((b₀ ^ 2 - t ^ 2) / 2) * (2 / θ) * (phi b₀ / (1 + b₀)) * t =
                  phi b₀ * exp ((b₀ ^ 2 - t ^ 2) / 2) * (2 * t / (θ * (1 + b₀))) := by
                field_simp
              rw [e]
              have h4 : 1 ≤ 2 * t / (θ * (1 + b₀)) := by
                rw [le_div_iff₀ (by positivity)]
                linarith
              have h5 : 0 < phi b₀ * exp ((b₀ ^ 2 - t ^ 2) / 2) := by positivity
              nlinarith
          _ ≤ exp ((b₀ ^ 2 - t ^ 2) / 2) * (2 / θ) * gaussianTail b₀ :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 := log_le_log (div_pos hG hG₀) h3
      rw [log_mul hE.ne' (by positivity), log_exp] at h4
      nlinarith
  have e : b₀ * ((t + t⁻¹) * G - G * b₀) = G * (b₀ * (t - b₀) + b₀ / t) := by
    field_simp
    ring
  calc b₀ * (phi t - G * b₀) ≤ b₀ * ((t + t⁻¹) * G - G * b₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0.le
    _ = G * (b₀ * (t - b₀) + b₀ / t) := e
    _ ≤ G * (-log (G / gaussianTail b₀) + log (2 / θ) + θ⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) hG.le
    _ = -(G * log (G / gaussianTail b₀)) + G * (log (2 / θ) + θ⁻¹) := by ring

section Bathtub

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_inner_le_phi_add {B : Set E} (hB : MeasurableSet B) {e : E} (he : ‖e‖ = 1)
    (t : ℝ) :
    ∫ x in B, ⟪e, x⟫ ∂stdGaussian E ≤ phi t + t * ((stdGaussian E).real B - gaussianTail t) := by
  have hint1 : Integrable (fun w ↦ B.indicator (fun w ↦ ⟪e, w⟫ - t) w) (stdGaussian E) :=
    ((B0070.integrable_inner_stdGaussian e).sub (integrable_const t)).indicator hB
  have hint2 : Integrable (fun w ↦ max (⟪e, w⟫ - t) 0) (stdGaussian E) :=
    ((B0070.integrable_inner_stdGaussian e).sub (integrable_const t)).pos_part
  have hle : ∫ w, B.indicator (fun w ↦ ⟪e, w⟫ - t) w ∂stdGaussian E ≤
      ∫ w, max (⟪e, w⟫ - t) 0 ∂stdGaussian E := by
    refine integral_mono hint1 hint2 fun w ↦ ?_
    by_cases hw : w ∈ B
    · simp only [indicator_of_mem hw]
      exact le_max_left _ _
    · simp only [indicator_of_notMem hw]
      exact le_max_right _ _
  rw [integral_indicator hB, integral_sub (B0070.integrable_inner_stdGaussian e).integrableOn
    (integrable_const t).integrableOn, setIntegral_const, smul_eq_mul,
    B0070.integral_posPart_inner_stdGaussian he] at hle
  have hG : gaussianTail t = 1 - B0070.normalCdf t := gaussianReal_real_Ioi t
  have hφ : B0070.phi t = phi t := rfl
  rw [hG]
  rw [hφ] at hle
  linarith

end Bathtub

theorem setIntegral_id_le_phi_add {B : Set ℝ} (hB : MeasurableSet B) (t : ℝ) :
    ∫ s in B, s ∂gaussianReal 0 1 ≤
      phi t + t * ((gaussianReal 0 1).real B - gaussianTail t) := by
  have hid : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint1 : Integrable (fun s ↦ B.indicator (fun s : ℝ ↦ s - t) s) (gaussianReal 0 1) :=
    (hid.sub (integrable_const t)).indicator hB
  have hint2 : Integrable (fun s : ℝ ↦ max (s - t) 0) (gaussianReal 0 1) :=
    (hid.sub (integrable_const t)).pos_part
  have hle : ∫ s, B.indicator (fun s : ℝ ↦ s - t) s ∂gaussianReal 0 1 ≤
      ∫ s, max (s - t) 0 ∂gaussianReal 0 1 := by
    refine integral_mono hint1 hint2 fun s ↦ ?_
    by_cases hs : s ∈ B
    · simp only [indicator_of_mem hs]
      exact le_max_left _ _
    · simp only [indicator_of_notMem hs]
      exact le_max_right _ _
  have hpos : ∫ s, max (s - t) 0 ∂gaussianReal 0 1 = phi t - t * gaussianTail t := by
    rw [B0070.integral_gaussianReal_eq]
    have e : (fun s ↦ B0070.phi s • max (s - t) 0) = fun s ↦ max (s - t) 0 * B0070.phi s := by
      funext s
      rw [smul_eq_mul, mul_comm]
    rw [e, B0070.integral_posPart_mul_phi, ← gaussianReal_real_Ioi t]
    rfl
  rw [integral_indicator hB, integral_sub hid.integrableOn (integrable_const t).integrableOn,
    setIntegral_const, smul_eq_mul, hpos] at hle
  linarith

theorem integral_indicator_Ioi_sq_sub_le {b : ℝ} (hb : 0 < b) :
    ∫ s, (Ioi b).indicator (fun s ↦ s ^ 2 - b ^ 2) s ∂gaussianReal 0 1 ≤ 2 * gaussianTail b := by
  rw [B0070.integral_gaussianReal_eq]
  have e : (fun s ↦ B0070.phi s • (Ioi b).indicator (fun s ↦ s ^ 2 - b ^ 2) s) =
      (Ioi b).indicator (fun s ↦ s ^ 2 * B0070.phi s - b ^ 2 * B0070.phi s) := by
    funext s
    by_cases hs : s ∈ Ioi b
    · simp only [indicator_of_mem hs, smul_eq_mul]
      ring
    · simp only [indicator_of_notMem hs, smul_zero]
  have h2 : IntegrableOn (fun s ↦ s ^ 2 * B0070.phi s) (Ioi b) :=
    (B0070.integrable_pow_mul_phi 2).integrableOn
  have h3 : IntegrableOn (fun s ↦ b ^ 2 * B0070.phi s) (Ioi b) :=
    (B0070.integrable_phi.const_mul _).integrableOn
  rw [e, integral_indicator measurableSet_Ioi, integral_sub h2 h3, integral_const_mul,
    B0070.integral_Ioi_sq_mul_phi, B0070.integral_Ioi_phi]
  have hG : gaussianTail b = 1 - B0070.normalCdf b := gaussianReal_real_Ioi b
  have hφ : B0070.phi b = phi b := rfl
  rw [← hG, hφ]
  have hM := phi_le_add_inv_mul_gaussianTail hb
  have e2 : b * ((b + b⁻¹) * gaussianTail b) = (b ^ 2 + 1) * gaussianTail b := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hM hb.le]

end B0124
