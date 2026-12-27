module

public import B0172.Gaussian.Partition
public import B0172.OrnsteinUhlenbeck.SpectralGap
public import Mathlib.Probability.Moments.Basic

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem pow_eight_le_exp_add_exp (t : ℝ) : t ^ 8 ≤ 40320 * (exp t + exp (-t)) := by
  have h := pow_div_factorial_le_exp _ (abs_nonneg t) 8
  have e8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [e8, div_le_iff₀ (by norm_num)] at h
  have habs : |t| ^ 8 = t ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
  have hle : exp |t| ≤ exp t + exp (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      linarith [exp_pos (-t)]
    · rw [abs_of_nonpos ht]
      linarith [exp_pos t]
  rw [habs] at h
  nlinarith

theorem integral_pow_eight_gaussianReal_le : ∫ t, t ^ 8 ∂gaussianReal 0 1 ≤ 161280 := by
  have hi1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hi2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hm1 : ∫ t, exp (1 * t) ∂gaussianReal 0 1 = exp (1 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1
    rw [mgf] at h
    rw [h]
    norm_num
  have hm2 : ∫ t, exp (-1 * t) ∂gaussianReal 0 1 = exp (1 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-1)
    rw [mgf] at h
    rw [h]
    norm_num
  have he : exp (1 / 2 : ℝ) ≤ 2 := by
    have := exp_one_lt_d9
    have h2 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hb : ∫ t, t ^ 8 ∂gaussianReal 0 1 ≤
      ∫ t, 40320 * (exp (1 * t) + exp (-1 * t)) ∂gaussianReal 0 1 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ by positivity)
      ((hi1.add hi2).const_mul _) (ae_of_all _ fun t ↦ ?_)
    simp only [one_mul, neg_one_mul]
    exact pow_eight_le_exp_add_exp t
  rw [integral_const_mul, integral_add hi1 hi2, hm1, hm2] at hb
  linarith

theorem integrable_inner_pow (v : EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    Integrable (fun x ↦ ⟪v, x⟫ ^ p) γ := by
  have h := (memLp_inner_stdGaussian v p (by simp)).integrable_norm_pow'
  refine h.mono' ((continuous_const.inner continuous_id).pow p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simp [norm_pow]

theorem integral_inner_pow_eight_le (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ ^ 8 ∂γ ≤ 161280 * ‖v‖ ^ 8 := by
  rw [integral_comp_inner v (ψ := fun t ↦ t ^ 8) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right integral_pow_eight_gaussianReal_le (by positivity)

theorem sq_setIntegral_le {E : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) γ) (hf1 : Integrable f γ) :
    (∫ x in E, f x ∂γ) ^ 2 ≤ (γ).real E * ∫ x in E, f x ^ 2 ∂γ := by
  have h := sq_integral_mul_le (μ := (γ).restrict E) (f := fun _ ↦ (1 : ℝ)) (g := f)
    (integrable_const _) hf.integrableOn (by simp only [one_mul]; exact hf1.integrableOn)
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at h
  rwa [measureReal_restrict_apply_univ] at h

theorem setIntegral_inner_sq_pow_four_le {E : Set (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 4 ≤ (γ).real E ^ 3 * (161280 * ‖v‖ ^ 8) := by
  have hp : 0 ≤ (γ).real E := measureReal_nonneg
  have h2 : (∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 2 ≤ (γ).real E * ∫ x in E, ⟪v, x⟫ ^ 4 ∂γ := by
    have h := sq_setIntegral_le (E := E) (f := fun x ↦ ⟪v, x⟫ ^ 2)
      (by simpa [← pow_mul] using integrable_inner_pow v 4) (integrable_inner_pow v 2)
    simpa [← pow_mul] using h
  have h4 : (∫ x in E, ⟪v, x⟫ ^ 4 ∂γ) ^ 2 ≤ (γ).real E * ∫ x in E, ⟪v, x⟫ ^ 8 ∂γ := by
    have h := sq_setIntegral_le (E := E) (f := fun x ↦ ⟪v, x⟫ ^ 4)
      (by simpa [← pow_mul] using integrable_inner_pow v 8) (integrable_inner_pow v 4)
    simpa [← pow_mul] using h
  have h8 : ∫ x in E, ⟪v, x⟫ ^ 8 ∂γ ≤ ∫ x, ⟪v, x⟫ ^ 8 ∂γ :=
    setIntegral_le_integral (integrable_inner_pow v 8)
      (ae_of_all _ fun x ↦ by positivity)
  have hI8 := integral_inner_pow_eight_le v
  have h40 : 0 ≤ ∫ x in E, ⟪v, x⟫ ^ 4 ∂γ := setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ by
    positivity)
  have h20 : 0 ≤ ∫ x in E, ⟪v, x⟫ ^ 2 ∂γ := setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ by
    positivity)
  calc (∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 4 = ((∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 2) ^ 2 := by ring
    _ ≤ ((γ).real E * ∫ x in E, ⟪v, x⟫ ^ 4 ∂γ) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (γ).real E ^ 2 * (∫ x in E, ⟪v, x⟫ ^ 4 ∂γ) ^ 2 := by ring
    _ ≤ (γ).real E ^ 2 * ((γ).real E * ∫ x in E, ⟪v, x⟫ ^ 8 ∂γ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (γ).real E ^ 3 * (161280 * ‖v‖ ^ 8) := by
        have := mul_le_mul_of_nonneg_left (h8.trans hI8) (pow_nonneg hp 3)
        nlinarith

theorem setIntegral_abs_inner_pow_eight_le {E : Set (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ x in E, |⟪v, x⟫| ∂γ) ^ 8 ≤ (γ).real E ^ 7 * (161280 * ‖v‖ ^ 8) := by
  have hp : 0 ≤ (γ).real E := measureReal_nonneg
  have h1 : (∫ x in E, |⟪v, x⟫| ∂γ) ^ 2 ≤ (γ).real E * ∫ x in E, ⟪v, x⟫ ^ 2 ∂γ := by
    have h := sq_setIntegral_le (E := E) (f := fun x ↦ |⟪v, x⟫|)
      (by simpa [sq_abs] using integrable_inner_pow v 2) (integrable_inner_stdGaussian v).abs
    simpa [sq_abs] using h
  have h4 := setIntegral_inner_sq_pow_four_le (E := E) v
  calc (∫ x in E, |⟪v, x⟫| ∂γ) ^ 8 = ((∫ x in E, |⟪v, x⟫| ∂γ) ^ 2) ^ 4 := by ring
    _ ≤ ((γ).real E * ∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 4 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ = (γ).real E ^ 4 * (∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 4 := by ring
    _ ≤ (γ).real E ^ 4 * ((γ).real E ^ 3 * (161280 * ‖v‖ ^ 8)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (γ).real E ^ 7 * (161280 * ‖v‖ ^ 8) := by ring

theorem norm_moment_pow_eight_le {E : Set (EuclideanSpace ℝ (Fin n))} (_hE : MeasurableSet E) :
    ‖moment E‖ ^ 8 ≤ 161280 * (γ).real E ^ 7 := by
  set m := moment E
  have hm : ‖m‖ ^ 2 ≤ ∫ x in E, |⟪m, x⟫| ∂γ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪m, moment E⟫ ≤ _
    rw [inner_moment]
    exact setIntegral_mono (integrable_inner_stdGaussian m).integrableOn
      (integrable_inner_stdGaussian m).abs.integrableOn fun x ↦ le_abs_self _
  have h := setIntegral_abs_inner_pow_eight_le (E := E) m
  have h0 : 0 ≤ ‖m‖ ^ 2 := sq_nonneg _
  have h16 : (‖m‖ ^ 8) ^ 2 ≤ (γ).real E ^ 7 * (161280 * ‖m‖ ^ 8) := by
    calc (‖m‖ ^ 8) ^ 2 = (‖m‖ ^ 2) ^ 8 := by ring
      _ ≤ (∫ x in E, |⟪m, x⟫| ∂γ) ^ 8 := pow_le_pow_left₀ h0 hm 8
      _ ≤ _ := h
  have hp7 : 0 ≤ (γ).real E ^ 7 := pow_nonneg measureReal_nonneg 7
  rcases (pow_nonneg (norm_nonneg m) 8).eq_or_lt with h8 | h8
  · rw [← h8]
    positivity
  · nlinarith

end B0172
