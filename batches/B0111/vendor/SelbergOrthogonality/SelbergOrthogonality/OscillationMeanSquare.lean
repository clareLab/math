module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Finset
open scoped ComplexConjugate

namespace Selberg

def normalizedSecondMoment (f : ℝ → ℂ) (T : ℝ) : ℝ :=
  Real.sqrt (T⁻¹ * ∫ t in -T..T, ‖f t‖ ^ 2)

theorem secondMoment_improve {M : ℝ → ℝ} {A C b δ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hrec : ∀ T : ℝ, 2 ≤ T → M T ≤ C + C * T ^ (-δ) * M (2 * T))
    (hstart : ∀ T : ℝ, 2 ≤ T → M T ≤ A * T ^ b) :
    ∀ T : ℝ, 2 ≤ T → M T ≤ (C + C * A * (2 : ℝ) ^ b) * T ^ max 0 (b - δ) := by
  intro T hT
  have hpos : 0 < T := by linarith
  have hpow : (2 * T) ^ b = (2 : ℝ) ^ b * T ^ b :=
    Real.mul_rpow (by norm_num) hpos.le
  calc
    M T ≤ C + C * T ^ (-δ) * M (2 * T) := hrec T hT
    _ ≤ C + C * T ^ (-δ) * (A * (2 * T) ^ b) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hstart (2 * T) (by linarith))
        (mul_nonneg hC (Real.rpow_nonneg hpos.le _))) _
    _ = C + (C * A * (2 : ℝ) ^ b) * T ^ (b - δ) := by
      rw [hpow, sub_eq_add_neg, Real.rpow_add hpos]
      ring
    _ ≤ _ := by
      rw [add_mul]
      have h₁ : 1 ≤ T ^ max 0 (b - δ) :=
        Real.one_le_rpow (by linarith) (le_max_left _ _)
      have h₂ : T ^ (b - δ) ≤ T ^ max 0 (b - δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hC)
        (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem secondMoment_bounded {M : ℝ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hrec : ∀ T : ℝ, 2 ≤ T → M T ≤ C + C * T ^ (-δ) * M (2 * T))
    (hstart : ∃ A b : ℝ, 0 ≤ A ∧ 0 ≤ b ∧ ∀ T : ℝ, 2 ≤ T → M T ≤ A * T ^ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 2 ≤ T → M T ≤ D := by
  obtain ⟨A, b, hA, hb, hbound⟩ := hstart
  have hi (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 2 ≤ T →
      M T ≤ D * T ^ max 0 (b - k * δ) := by
    induction k with
    | zero =>
        exact ⟨A, hA, by simpa only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hb] using hbound⟩
    | succ k ih =>
        obtain ⟨D, hD, hbound'⟩ := ih
        have he : max 0 (max 0 (b - k * δ) - δ) = max 0 (b - (k + 1 : ℕ) * δ) := by
          push_cast
          rw [show b - ((k : ℝ) + 1) * δ = (b - k * δ) - δ by ring]
          rcases le_total 0 (b - k * δ) with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h, max_eq_left (by linarith : 0 - δ ≤ 0),
              max_eq_left (by linarith : b - (k : ℝ) * δ - δ ≤ 0)]
        exact ⟨C + C * D * (2 : ℝ) ^ max 0 (b - k * δ), by positivity,
          by simpa only [he] using secondMoment_improve hD hC hrec hbound'⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (b / δ)
  have hk' : b - k * δ ≤ 0 := by linarith [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨D, hD, hbound'⟩ := hi k
  exact ⟨D, hD, by simpa only [max_eq_left hk', Real.rpow_zero, mul_one] using hbound'⟩

private theorem memLp_vertical (f : ℝ → ℂ) (hf : Continuous f) (T : ℝ) :
    MemLp f 2 ((volume : Measure ℝ).restrict (Ioc (-T) T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-T) T) hf.continuousOn
  have hfinite : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-T) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))

theorem integral_norm_mul_le_secondMoment {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖f t * g t‖) ≤
      T * normalizedSecondMoment f T * normalizedSecondMoment g T := by
  have ht : -T ≤ T := by linarith
  have hf' : MemLp f (ENNReal.ofReal 2) ((volume : Measure ℝ).restrict (Ioc (-T) T)) := by
    simpa using memLp_vertical f hf T
  have hg' : MemLp g (ENNReal.ofReal 2) ((volume : Measure ℝ).restrict (Ioc (-T) T)) := by
    simpa using memLp_vertical g hg T
  simp only [normalizedSecondMoment, intervalIntegral.integral_of_le ht, norm_mul]
  rw [Real.sqrt_mul (inv_nonneg.mpr hT.le), Real.sqrt_mul (inv_nonneg.mpr hT.le)]
  have he : T * (Real.sqrt T⁻¹ * Real.sqrt (∫ t in Ioc (-T) T, ‖f t‖ ^ 2)) *
      (Real.sqrt T⁻¹ * Real.sqrt (∫ t in Ioc (-T) T, ‖g t‖ ^ 2)) =
      Real.sqrt (∫ t in Ioc (-T) T, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t in Ioc (-T) T, ‖g t‖ ^ 2) := by
    have h := Real.sq_sqrt (show 0 ≤ T⁻¹ from inv_nonneg.mpr hT.le)
    rw [show T * (Real.sqrt T⁻¹ * Real.sqrt (∫ t in Ioc (-T) T, ‖f t‖ ^ 2)) *
        (Real.sqrt T⁻¹ * Real.sqrt (∫ t in Ioc (-T) T, ‖g t‖ ^ 2)) =
        T * (Real.sqrt T⁻¹ ^ 2) * Real.sqrt (∫ t in Ioc (-T) T, ‖f t‖ ^ 2) *
          Real.sqrt (∫ t in Ioc (-T) T, ‖g t‖ ^ 2) by ring,
      h, mul_inv_cancel₀ hT.ne', one_mul]
  rw [he, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'

private theorem norm_integral_pure_frequency {T : ℝ} (u : ℝ) :
    ‖(∫ t in -T..T, Complex.exp (((u : ℂ) * Complex.I) * (t : ℂ)))‖ ≤
      if u = 0 then 2 * |T| else 2 / |u| := by
  split_ifs with h
  · subst u
    simp [intervalIntegral.integral_const, Complex.norm_real, Real.norm_eq_abs,
      show T - -T = 2 * T by ring]
  rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) Complex.I_ne_zero),
    norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  norm_num

theorem exponentialPolynomial_secondMoment {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖∑ n ∈ s, c n * Complex.exp (((u n : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2) ≤
      ∑ n ∈ s, ∑ m ∈ s, ‖c n‖ * ‖c m‖ *
        (if u n = u m then 2 * T else 2 / |u n - u m|) := by
  let term (n m : ι) (t : ℝ) :=
    (c n * conj (c m)) * Complex.exp ((((u n - u m : ℝ) : ℂ) * Complex.I) * (t : ℂ))
  have he (t : ℝ) :
      ((‖∑ n ∈ s, c n * Complex.exp (((u n : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, term n m t := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
    apply sum_congr rfl
    intro n _
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    dsimp [term]
    rw [show c n * Complex.exp ((u n : ℂ) * Complex.I * t) *
        (conj (c m) * Complex.exp ((u m : ℂ) * -Complex.I * t)) =
      (c n * conj (c m)) * (Complex.exp ((u n : ℂ) * Complex.I * t) *
        Complex.exp ((u m : ℂ) * -Complex.I * t)) by ring, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hc (n m : ι) : Continuous (term n m) := by unfold term; fun_prop
  have hcaster : (((∫ t in -T..T,
      ‖∑ n ∈ s, c n * Complex.exp (((u n : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ s, ∑ m ∈ s, ∫ t in -T..T, term n m t := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro n _
      exact intervalIntegral.integral_finsetSum fun m _ => (hc n m).intervalIntegrable _ _
    · intro n _
      exact (continuous_finsetSum _ fun m _ => hc n m).intervalIntegrable _ _
  have hn : 0 ≤ ∫ t in -T..T,
        ‖∑ n ∈ s, c n * Complex.exp (((u n : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  calc
    _ = ‖∑ n ∈ s, ∑ m ∈ s, ∫ t in -T..T, term n m t‖ := by
      rw [← hcaster, Complex.norm_real, Real.norm_of_nonneg hn]
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, ‖∫ t in -T..T, term n m t‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum fun n _ => norm_sum_le _ _
    _ ≤ _ := by
      refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
      unfold term
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_eq_zero, abs_of_nonneg hT] using
          (norm_integral_pure_frequency (T := T) (u n - u m))) (by positivity)

end Selberg
