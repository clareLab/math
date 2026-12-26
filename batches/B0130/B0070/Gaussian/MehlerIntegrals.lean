module

public import B0070.Gaussian.Mehler

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integral_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, mehlerKernel s x z ∂γ[n] = 1 := by
  have h := integral_comp_eq_integral_mul_mehlerKernel hs x (fun _ ↦ 1)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

theorem integral_inner_mul_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (v x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪v, z⟫ * mehlerKernel s x z ∂γ[n] = s * ⟪v, x⟫ := by
  rw [← integral_comp_eq_integral_mul_mehlerKernel hs x (fun z ↦ ⟪v, z⟫)]
  simp_rw [inner_add_right, inner_smul_right]
  rw [integral_add (integrable_const _) ((integrable_inner_stdGaussian v).const_mul _),
    integral_const, integral_const_mul, integral_inner_stdGaussian]
  simp

theorem mehlerKernel_comp {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x w : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s x (s • x + √(1 - s ^ 2) • w) = ((√(1 - s ^ 2)) ^ n)⁻¹ *
      exp (s ^ 2 * ‖x‖ ^ 2 / 2 + (⟪(s * √(1 - s ^ 2)) • x, w⟫ + -(s ^ 2 / 2) * ‖w‖ ^ 2)) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  rw [mehlerKernel_eq hs, add_sub_cancel_left]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc2, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hc2, inner_smul_left,
    inner_smul_right, inner_smul_left]
  simp only [conj_trivial]
  field_simp
  ring

theorem integral_mehlerKernel_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, mehlerKernel s x z ^ 2 ∂γ[n] =
      ((√(1 - s ^ 2) * √(1 + s ^ 2)) ^ n)⁻¹ * exp (s ^ 2 / (1 + s ^ 2) * ‖x‖ ^ 2) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h2 : 0 < 1 + s ^ 2 := by positivity
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  have h := integral_comp_eq_integral_mul_mehlerKernel hs x (fun z ↦ mehlerKernel s x z)
  simp_rw [← sq] at h
  rw [← h]
  simp_rw [mehlerKernel_comp hs x, exp_add]
  rw [integral_const_mul, integral_const_mul]
  have h3 := integral_exp_inner_add_sq (n := n) (β := -(s ^ 2 / 2)) (by nlinarith [sq_nonneg s])
    ((s * √(1 - s ^ 2)) • x)
  simp_rw [← exp_add] at h3 ⊢
  rw [h3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hc2,
    show 1 - 2 * -(s ^ 2 / 2) = 1 + s ^ 2 by ring, mul_pow, inv_mul_eq_div, ← mul_assoc]
  rw [show exp (s ^ 2 * ‖x‖ ^ 2 / 2) * (√(1 + s ^ 2) ^ n)⁻¹ * exp (s ^ 2 * (1 - s ^ 2) * ‖x‖ ^ 2 /
    (2 * (1 + s ^ 2))) = (√(1 + s ^ 2) ^ n)⁻¹ * exp (s ^ 2 / (1 + s ^ 2) * ‖x‖ ^ 2) by
    rw [mul_comm (exp _), mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring]
  field_simp

theorem integrable_mehlerKernel_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ mehlerKernel s x z ^ 2) (γ[n]) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set c0 := ((√(1 - s ^ 2)) ^ n)⁻¹
  refine ((integrable_mul_exp_norm (n := n) 0 (2 * (‖x‖ / (1 - s ^ 2)))).const_mul
    (c0 ^ 2)).mono' (by
      have : Continuous fun z ↦ mehlerKernel s x z := by unfold mehlerKernel; fun_prop
      exact (this.pow 2).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hk := mehlerKernel_le hs (le_refl ‖x‖) z
  have hk0 := (mehlerKernel_pos hs x z).le
  calc mehlerKernel s x z ^ 2 ≤ (c0 * exp (‖x‖ / (1 - s ^ 2) * ‖z‖)) ^ 2 :=
        pow_le_pow_left₀ hk0 hk 2
    _ = c0 ^ 2 * ((1 + ‖z‖) ^ 0 * exp (2 * (‖x‖ / (1 - s ^ 2)) * ‖z‖)) := by
        rw [mul_pow, ← exp_nat_mul]
        push_cast
        ring_nf

end B0070
