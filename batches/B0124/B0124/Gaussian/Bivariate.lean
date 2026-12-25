module

public import B0124.Gaussian.Projection

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_orthogonalProjection_singleton {w₁ : E} (h1 : ‖w₁‖ = 1) (w₂ : E) :
    ‖(ℝ ∙ w₁)ᗮ.orthogonalProjectionOnto w₂‖ = √(‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) := by
  have h := (ℝ ∙ w₁).norm_sq_eq_add_norm_sq_starProjection w₂
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) h1, norm_smul, h1, mul_one,
    Real.norm_eq_abs, sq_abs] at h
  have h2 : ‖(ℝ ∙ w₁)ᗮ.orthogonalProjectionOnto w₂‖ = ‖(ℝ ∙ w₁)ᗮ.starProjection w₂‖ := rfl
  rw [h2, ← Real.sqrt_sq (norm_nonneg ((ℝ ∙ w₁)ᗮ.starProjection w₂))]
  congr 1
  linarith

theorem integral_mul_comp_inner_inner {w₁ w₂ : E} (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {C : ℝ} (hfC : ∀ t, |f t| ≤ C)
    (hgC : ∀ t, |g t| ≤ C) :
    ∫ x, f ⟪w₁, x⟫ * g ⟪w₂, x⟫ ∂stdGaussian E =
      ∫ t, f t * ∫ b, g (⟪w₁, w₂⟫ * t + √(1 - ⟪w₁, w₂⟫ ^ 2) * b) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfC 0)
  have hint : Integrable (fun x ↦ f ⟪w₁, x⟫ * g ⟪w₂, x⟫) (stdGaussian E) := by
    refine (integrable_const (C * C)).mono'
      (by fun_prop : Continuous fun x ↦ f ⟪w₁, x⟫ * g ⟪w₂, x⟫).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hfC _) (hgC _) (abs_nonneg _) hC
  rw [(integral_split w₁ h1 hint).2]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  set W := (ℝ ∙ w₁)ᗮ
  have hi1 : ∀ w : W, ⟪w₁, t • w₁ + (w : E)⟫ = t := fun w ↦ by
    rw [inner_smul_add_of_mem_orthogonal w.2 t, h1]
    ring
  have hi2 : ∀ w : W, ⟪w₂, t • w₁ + (w : E)⟫ =
      ⟪w₁, w₂⟫ * t + ⟪W.orthogonalProjectionOnto w₂, w⟫ := fun w ↦ by
    have hp : ⟪W.orthogonalProjectionOnto w₂, w⟫ = ⟪w₂, (w : E)⟫ := by
      rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        real_inner_comm]
    rw [inner_add_right, inner_smul_right, hp, real_inner_comm w₁ w₂]
    ring
  simp only [hi1, hi2]
  rw [integral_const_mul]
  congr 1
  have hψ : StronglyMeasurable fun y : ℝ ↦ g (⟪w₁, w₂⟫ * t + y) :=
    (hg.comp (continuous_const.add continuous_id)).stronglyMeasurable
  rw [integral_comp_inner (W.orthogonalProjectionOnto w₂) hψ,
    norm_orthogonalProjection_singleton h1, h2, one_pow]

theorem integral_comp_affine_gaussianReal (g : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ b, g (a + σ * b) ∂gaussianReal 0 1 = ∫ y, phi ((y - a) / σ) / σ * g y := by
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  set k : ℝ → ℝ := fun y ↦ phi ((y - a) / σ) * g y
  have hk : ∀ b, phi b * g (a + σ * b) = k (a + σ * b) := fun b ↦ by
    simp only [k]
    congr 2
    field_simp
    ring
  simp only [hk]
  have h1 := Measure.integral_comp_mul_left (fun y ↦ k (a + y)) σ
  rw [h1, integral_add_left_eq_self (μ := volume) k a, abs_inv, abs_of_pos hσ, smul_eq_mul,
    ← integral_const_mul]
  congr 1
  ext y
  simp only [k]
  ring

theorem integrable_of_continuous_of_eq_zero {g : ℝ → ℝ} (hg : Continuous g) {α β : ℝ}
    (hgs : ∀ t ∉ Icc α β, g t = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hgs)

theorem integral_mul_integral_comp_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) {α₁ β₁ α₂ β₂ : ℝ}
    (hfs : ∀ t ∉ Icc α₁ β₁, f t = 0) (hgs : ∀ t ∉ Icc α₂ β₂, g t = 0) {c σ M : ℝ}
    (hσ : 0 < σ)
    (hM : ∀ t ∈ Icc α₁ β₁, ∀ y ∈ Icc α₂ β₂, phi t * (phi ((y - c * t) / σ) / σ) ≤ M) :
    ∫ t, f t * ∫ b, g (c * t + σ * b) ∂gaussianReal 0 1 ∂gaussianReal 0 1 ≤
      M * ((∫ t, f t) * ∫ y, g y) := by
  have hfi := integrable_of_continuous_of_eq_zero hf hfs
  have hgi := integrable_of_continuous_of_eq_zero hg hgs
  simp only [integral_comp_affine_gaussianReal g hσ]
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  rw [show M * ((∫ t, f t) * ∫ y, g y) = ∫ t, f t * (M * ∫ y, g y) by
    rw [integral_mul_const]
    ring]
  refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ ?_) (hfi.mul_const _)
    (ae_of_all _ fun t ↦ ?_)
  · refine mul_nonneg (phi_nonneg t) (mul_nonneg (hf0 t) ?_)
    refine integral_nonneg fun y ↦ mul_nonneg ?_ (hg0 y)
    exact div_nonneg (phi_nonneg _) hσ.le
  · dsimp only
    by_cases ht : t ∈ Icc α₁ β₁
    · rw [← mul_assoc, mul_comm (phi t), mul_assoc, ← integral_const_mul (phi t)]
      refine mul_le_mul_of_nonneg_left ?_ (hf0 t)
      rw [← integral_const_mul]
      have hint : Integrable fun y ↦ phi t * (phi ((y - c * t) / σ) / σ * g y) := by
        have hc : Continuous fun y ↦ phi t * (phi ((y - c * t) / σ) / σ * g y) := by
          have : Continuous fun y ↦ phi ((y - c * t) / σ) :=
            continuous_phi.comp ((continuous_id.sub continuous_const).div_const σ)
          exact continuous_const.mul ((this.div_const σ).mul hg)
        refine (hgi.const_mul (phi t * (1 / 2 / σ))).mono' hc.aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg t)
          (mul_nonneg (div_nonneg (phi_nonneg _) hσ.le) (hg0 y)))]
        have : phi ((y - c * t) / σ) / σ ≤ 1 / 2 / σ :=
          div_le_div_of_nonneg_right (phi_le_half _) hσ.le
        have := mul_le_mul_of_nonneg_right this (hg0 y)
        have := mul_le_mul_of_nonneg_left this (phi_nonneg t)
        linarith
      refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ ?_) (hgi.const_mul M)
        (ae_of_all _ fun y ↦ ?_)
      · exact mul_nonneg (phi_nonneg t) (mul_nonneg (div_nonneg (phi_nonneg _) hσ.le) (hg0 y))
      · dsimp only
        by_cases hy : y ∈ Icc α₂ β₂
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM t ht y hy) (hg0 y)
        · simp [hgs y hy]
    · simp [hfs t ht]

theorem mul_phi_mul_phi_le {r t y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 < t) (hy : 0 < y) :
    r * (phi t * (phi ((y + r * t) / √(1 - r ^ 2)) / √(1 - r ^ 2))) ≤
      phi t / t * (phi y / y) * exp (-1) := by
  set σ := √(1 - r ^ 2) with hσdef
  have hs : 0 < 1 - r ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := by linarith
  have hσ : 0 < σ := Real.sqrt_pos.2 hs
  have hσ2 : σ ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hs.le
  set u := (y + r * t) / σ with hu
  set z := r * t * y / (1 - r) with hz
  have hz0 : 0 < z := div_pos (mul_pos (mul_pos hr0 ht) hy) h1r
  have hu2 : u ^ 2 * (1 - r ^ 2) = (y + r * t) ^ 2 := by
    rw [hu, div_pow, hσ2]
    field_simp
  have hz2 : z * (1 - r) = r * t * y := by
    rw [hz]
    field_simp
  have hexp : (y ^ 2 - u ^ 2) / 2 ≤ -z := by
    have key : (y ^ 2 - u ^ 2) * (1 - r ^ 2) ≤ (-z * 2) * (1 - r ^ 2) := by
      have e1 : (-z * 2) * (1 - r ^ 2) = -2 * (z * (1 - r)) * (1 + r) := by ring
      rw [e1, hz2, sub_mul, hu2]
      nlinarith [sq_nonneg (r * y - r * t)]
    have := le_of_mul_le_mul_right key hs
    linarith
  have hze : z * exp (-z) ≤ exp (-1) := by
    have := Real.add_one_le_exp (z - 1)
    have h2 : z ≤ exp (z - 1) := by linarith
    calc z * exp (-z) ≤ exp (z - 1) * exp (-z) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; ring_nf
  have hσr : 1 - r ≤ σ := by
    rw [← Real.sqrt_sq h1r.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hphi : phi u = phi y * exp ((y ^ 2 - u ^ 2) / 2) := phi_eq_mul_exp y u
  rw [hphi]
  have hty : 0 < t * y := mul_pos ht hy
  have key : r * exp ((y ^ 2 - u ^ 2) / 2) / σ ≤ exp (-1) / (t * y) := by
    have h1 : r * exp ((y ^ 2 - u ^ 2) / 2) ≤ r * exp (-z) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) hr0.le
    rw [div_le_div_iff₀ hσ hty]
    calc r * exp ((y ^ 2 - u ^ 2) / 2) * (t * y) ≤ r * exp (-z) * (t * y) :=
          mul_le_mul_of_nonneg_right h1 hty.le
      _ = z * exp (-z) * (1 - r) := by linear_combination (-exp (-z)) * hz2
      _ ≤ exp (-1) * σ := mul_le_mul hze hσr h1r.le (exp_pos _).le
  have hp := phi_pos t
  have hq := phi_pos y
  calc r * (phi t * (phi y * exp ((y ^ 2 - u ^ 2) / 2) / σ))
      = phi t * phi y * (r * exp ((y ^ 2 - u ^ 2) / 2) / σ) := by ring
    _ ≤ phi t * phi y * (exp (-1) / (t * y)) :=
        mul_le_mul_of_nonneg_left key (mul_pos hp hq).le
    _ = phi t / t * (phi y / y) * exp (-1) := by field_simp

theorem phi_div_le_of_mem {z η t : ℝ} (hz : 2 ≤ z) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ht : t ∈ Icc (z - η / z) z) : phi t / t ≤ 4 * exp 1 * gaussianTail z := by
  have hz0 : 0 < z := by linarith
  have hδ : η / z ≤ 1 / 2 := by
    rw [div_le_iff₀ hz0]
    linarith
  have ht1 : z / 2 ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith
  have hphi : phi t ≤ exp 1 * phi z := by
    rw [phi_eq_mul_exp z t, mul_comm]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (phi_nonneg z)
    have h1 : z - t ≤ η / z := by linarith [ht.1]
    have h2 : (z - t) * (z + t) ≤ η / z * (2 * z) :=
      mul_le_mul h1 (by linarith [ht.2]) (by linarith [ht.2]) (div_nonneg hη0 hz0.le)
    have h3 : η / z * (2 * z) = 2 * η := by field_simp
    nlinarith
  have hm := phi_div_le_two_mul_gaussianTail (by linarith : (1 : ℝ) ≤ z)
  have he := exp_pos 1
  calc phi t / t ≤ exp 1 * phi z / (z / 2) :=
        div_le_div₀ (mul_nonneg he.le (phi_nonneg z)) hphi (by linarith) ht1
    _ = 2 * exp 1 * (phi z / z) := by field_simp
    _ ≤ 2 * exp 1 * (2 * gaussianTail z) := mul_le_mul_of_nonneg_left hm (by linarith)
    _ = 4 * exp 1 * gaussianTail z := by ring

end B0124
