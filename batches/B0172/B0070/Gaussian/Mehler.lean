module

public import B0070.Gaussian.Density

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def mehlerKernel (s : ℝ) (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((√(1 - s ^ 2)) ^ n)⁻¹ *
    exp ((2 * s * ⟪x, z⟫ - s ^ 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)) / (2 * (1 - s ^ 2)))

theorem mehlerKernel_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x z : EuclideanSpace ℝ (Fin n)) :
    0 < mehlerKernel s x z := by
  have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have := Real.sqrt_pos.2 this
  unfold mehlerKernel
  positivity

theorem mehlerKernel_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x z : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s x z = ((√(1 - s ^ 2)) ^ n)⁻¹ *
      exp (‖z‖ ^ 2 / 2 - ‖z - s • x‖ ^ 2 / (2 * (1 - s ^ 2))) := by
  have h : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  unfold mehlerKernel
  congr 2
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  field_simp
  ring

theorem gaussianDensity_mul_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x z : EuclideanSpace ℝ (Fin n)) :
    gaussianDensity n z * mehlerKernel s x z =
      |((√(1 - s ^ 2)) ^ n)⁻¹| * gaussianDensity n ((√(1 - s ^ 2))⁻¹ • (z - s • x)) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  rw [mehlerKernel_eq hs, abs_of_pos (by positivity), gaussianDensity, gaussianDensity, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
  have : ‖z‖ ^ 2 / 2 - ‖z - s • x‖ ^ 2 / (2 * (1 - s ^ 2)) + -‖z‖ ^ 2 / 2 =
      -((√(1 - s ^ 2))⁻¹ * ‖z - s • x‖) ^ 2 / 2 := by
    rw [mul_pow, inv_pow, hc2]
    field_simp
    ring
  calc ((√(2 * π)) ^ n)⁻¹ * exp (-‖z‖ ^ 2 / 2) * (((√(1 - s ^ 2)) ^ n)⁻¹ *
        exp (‖z‖ ^ 2 / 2 - ‖z - s • x‖ ^ 2 / (2 * (1 - s ^ 2))))
      = ((√(1 - s ^ 2)) ^ n)⁻¹ * (((√(2 * π)) ^ n)⁻¹ *
        exp (‖z‖ ^ 2 / 2 - ‖z - s • x‖ ^ 2 / (2 * (1 - s ^ 2)) + -‖z‖ ^ 2 / 2)) := by
        rw [exp_add]
        ring
    _ = _ := by rw [this]

theorem integral_comp_eq_integral_mehlerKernel_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → F) :
    ∫ w, g (s • x + √(1 - s ^ 2) • w) ∂γ[n] =
      ∫ z, mehlerKernel s x z • g z ∂γ[n] := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hc := Real.sqrt_pos.2 h1
  set c := √(1 - s ^ 2)
  set G : EuclideanSpace ℝ (Fin n) → F := fun z ↦ gaussianDensity n (c⁻¹ • (z - s • x)) • g z
  rw [integral_stdGaussian_eq, integral_stdGaussian_eq]
  have hG : ∀ w, gaussianDensity n w • g (s • x + c • w) = G (s • x + c • w) := by
    intro w
    simp only [G, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  simp_rw [hG]
  have h2 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun w ↦ G (s • x + w)) c
  rw [h2, integral_add_left_eq_self (fun w ↦ G w) (s • x), finrank_euclideanSpace_fin,
    ← integral_smul]
  congr 1
  ext z
  simp only [G, smul_smul]
  congr 1
  rw [← inv_pow, gaussianDensity_mul_mehlerKernel hs x z, inv_pow]

theorem integral_comp_eq_integral_mul_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ w, g (s • x + √(1 - s ^ 2) • w) ∂γ[n] =
      ∫ z, g z * mehlerKernel s x z ∂γ[n] := by
  rw [integral_comp_eq_integral_mehlerKernel_smul hs]
  simp_rw [smul_eq_mul, mul_comm]

theorem integrable_mul_exp_norm (k : ℕ) (β : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖) ^ k * exp (β * ‖z‖))
      (γ[n]) := by
  have h := (integrable_exp_mul_sq_norm (n := n) (β := 1 / 4) (by norm_num)).const_mul
    (exp ((k + |β|) ^ 2))
  refine h.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hz := norm_nonneg z
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖z‖) ^ k ≤ exp (k * ‖z‖) := by
    calc (1 + ‖z‖) ^ k ≤ exp ‖z‖ ^ k := by
          gcongr
          linarith [add_one_le_exp ‖z‖]
      _ = exp (k * ‖z‖) := by rw [← exp_nat_mul]
  have h2 : exp (k * ‖z‖) * exp (β * ‖z‖) ≤ exp ((k + |β|) ^ 2) * exp (1 / 4 * ‖z‖ ^ 2) := by
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.2
    have : β * ‖z‖ ≤ |β| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self β) hz
    nlinarith [sq_nonneg (‖z‖ / 2 - (k + |β|)), abs_nonneg β]
  calc (1 + ‖z‖) ^ k * exp (β * ‖z‖) ≤ exp (k * ‖z‖) * exp (β * ‖z‖) := by gcongr
    _ ≤ _ := h2

theorem mehlerKernel_le {s R : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) (z : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s x z ≤ ((√(1 - s ^ 2)) ^ n)⁻¹ * exp (R / (1 - s ^ 2) * ‖z‖) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hc := Real.sqrt_pos.2 h1
  unfold mehlerKernel
  gcongr
  rw [div_le_iff₀ (by positivity)]
  have h2 : 2 * s * ⟪x, z⟫ ≤ 2 * (R * ‖z‖) := by
    have h3 : |s * ⟪x, z⟫| ≤ R * ‖z‖ := by
      rw [abs_mul]
      have := abs_real_inner_le_norm x z
      have hs' : |s| ≤ 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
      calc |s| * |⟪x, z⟫| ≤ 1 * (‖x‖ * ‖z‖) := by gcongr
        _ ≤ R * ‖z‖ := by rw [one_mul]; gcongr
    linarith [le_abs_self (s * ⟪x, z⟫)]
  have : 0 ≤ s ^ 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by positivity
  have : R / (1 - s ^ 2) * ‖z‖ * (2 * (1 - s ^ 2)) = 2 * (R * ‖z‖) := by
    field_simp
  nlinarith

end B0070
