module

public import B0049.OneDim.TruncNormal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0049

open MeasureTheory Real Set Finset

noncomputable def gaussPartial (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, exp (-s ^ 2 / 2)

noncomputable def gaussPartialTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1 / 2 : ℝ) ^ i / (i.factorial : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1))

theorem integral_expTaylor (n : ℕ) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, ∑ i ∈ range n, (-s ^ 2 / 2) ^ i / (i.factorial : ℝ) =
      gaussPartialTaylor n x := by
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
    apply Continuous.intervalIntegrable
    fun_prop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : (fun s : ℝ ↦ (-s ^ 2 / 2) ^ i / (i.factorial : ℝ)) =
      fun s ↦ (-1 / 2 : ℝ) ^ i / (i.factorial : ℝ) * s ^ (2 * i) := by
    ext s
    rw [show -s ^ 2 / 2 = (-1 / 2) * s ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  simp

theorem gaussPartial_sub_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ 2) :
    |gaussPartial x - gaussPartialTaylor n x| ≤
      x ^ (2 * n + 1) / (2 ^ n * (2 * n + 1)) * ((n.succ : ℝ) / (n.factorial * n)) := by
  rw [gaussPartial, ← integral_expTaylor, ← intervalIntegral.integral_sub (by
    apply Continuous.intervalIntegrable
    fun_prop) (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  set c : ℝ := (n.succ : ℝ) / (n.factorial * n)
  have hc : 0 ≤ c := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := x)
    (f := fun s ↦ exp (-s ^ 2 / 2) - ∑ i ∈ range n, (-s ^ 2 / 2) ^ i / (i.factorial : ℝ))
    (g := fun s ↦ c * (2 ^ n)⁻¹ * s ^ (2 * n)) hx0
    (ae_of_all _ fun s hs ↦ by
      have hs2 : s ^ 2 ≤ 2 := by nlinarith [hs.1, hs.2]
      have h1 : |-s ^ 2 / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg s]
      have := Real.exp_bound h1 hn
      rw [Real.norm_eq_abs]
      refine this.trans (le_of_eq ?_)
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg s), abs_two, div_pow, ← pow_mul]
      simp only [c]
      ring)
    (by
      apply Continuous.intervalIntegrable
      fun_prop)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [c]
  push_cast
  rw [zero_pow (by omega), sub_zero]
  field_simp

theorem gaussPartial_mono {x y : ℝ} (hxy : x ≤ y) : gaussPartial x ≤ gaussPartial y := by
  unfold gaussPartial
  have h := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := y)
    (f := fun s ↦ exp (-s ^ 2 / 2)) (μ := volume)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have : 0 ≤ ∫ s in x..y, exp (-s ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hxy fun s _ ↦ (exp_pos _).le
  linarith

theorem gaussPartial_eq (x : ℝ) : gaussPartial x = √(2 * π) * ∫ s in (0 : ℝ)..x, phi s := by
  rw [gaussPartial, ← intervalIntegral.integral_const_mul]
  congr 1
  ext s
  have : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [phi]
  field_simp

theorem mills_eq_gaussPartial (t : ℝ) :
    mills t = exp (t ^ 2 / 2) * (√(π / 2) - gaussPartial t) := by
  have h := mills_eq t
  have ht : ∫ s in Ioi t, phi s = tail t := rfl
  rw [ht, tail_eq, mul_sub, ← gaussPartial_eq, sqrt_two_pi_eq] at h
  have e : exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) = 1 := by
    rw [← exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, exp_zero]
  calc mills t = exp (t ^ 2 / 2) * (exp (-t ^ 2 / 2) * mills t) := by
        rw [← mul_assoc, e, one_mul]
    _ = exp (t ^ 2 / 2) * (√(π / 2) - gaussPartial t) := by
        rw [← h]
        ring

theorem sqrt_pi_div_two_bounds : (1.253314 : ℝ) < √(π / 2) ∧ √(π / 2) < 1.253315 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

theorem exp_upper (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 * 7 / 4320 := by
  have := Real.exp_bound' h0 h1 (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

theorem exp_neg_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 - x ^ 6 * 7 / 4320 ≤ exp (-x) := by
  have h : |-x| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have := Real.exp_bound h (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg h0] at this
  rw [abs_le] at this
  norm_num at this
  linarith [this.1]

theorem mills_sqrt_pi_div_two_lt : mills (√(π / 2)) < 0.578 := by
  obtain ⟨hl, hu⟩ := sqrt_pi_div_two_bounds
  have hpos : 0 < √(π / 2) - gaussPartial (√(π / 2)) := by
    have h := mills_pos (√(π / 2))
    rw [mills_eq_gaussPartial] at h
    exact (pos_iff_pos_of_mul_pos h).1 (exp_pos _)
  rw [mills_eq_gaussPartial, Real.sq_sqrt (by positivity)]
  have hI := gaussPartial_sub_le 6 (by norm_num) (x := 1.253314) (by norm_num) (by norm_num)
  rw [abs_le] at hI
  have hmono := gaussPartial_mono (x := 1.253314) hl.le
  have hpi := pi_lt_d6
  have hE : exp (π / 2 / 2) ≤ exp 0.7853983 := exp_le_exp.2 (by linarith)
  have hE2 := exp_upper 0.7853983 (by norm_num) (by norm_num)
  have hB : √(π / 2) - gaussPartial (√(π / 2)) ≤
      1.253315 - gaussPartialTaylor 6 1.253314 +
        1.253314 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6)) := by
    have hlo : gaussPartialTaylor 6 1.253314 - 1.253314 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6)) ≤
        gaussPartial 1.253314 := by
      have := hI.1
      norm_num [Nat.factorial] at this ⊢
      linarith
    linarith [hlo, hmono, hu]
  have hval : (1 + 0.7853983 + 0.7853983 ^ 2 / 2 + 0.7853983 ^ 3 / 6 + 0.7853983 ^ 4 / 24 +
      0.7853983 ^ 5 / 120 + 0.7853983 ^ 6 * 7 / 4320 : ℝ) *
      (1.253315 - gaussPartialTaylor 6 1.253314 + 1.253314 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6))) <
      0.578 := by
    simp only [gaussPartialTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  calc exp (π / 2 / 2) * (√(π / 2) - gaussPartial (√(π / 2)))
      ≤ exp 0.7853983 * (√(π / 2) - gaussPartial (√(π / 2))) :=
        mul_le_mul_of_nonneg_right hE hpos.le
    _ ≤ (1 + 0.7853983 + 0.7853983 ^ 2 / 2 + 0.7853983 ^ 3 / 6 + 0.7853983 ^ 4 / 24 +
          0.7853983 ^ 5 / 120 + 0.7853983 ^ 6 * 7 / 4320) *
        (1.253315 - gaussPartialTaylor 6 1.253314 +
          1.253314 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6))) :=
        mul_le_mul hE2 hB hpos.le (by norm_num)
    _ < 0.578 := hval

theorem tail_neg (t : ℝ) : tail (-t) = 1 / 2 + ∫ s in (0 : ℝ)..t, phi s := by
  rw [tail_eq]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (f := phi)
  simp only [phi_neg, neg_zero] at h
  have h2 := intervalIntegral.integral_symm (μ := volume) (f := phi) 0 (-t)
  linarith

theorem one_lt_truncMean : 1 < truncMean 0.482 := by
  obtain ⟨hl, hu⟩ := sqrt_pi_div_two_bounds
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have htail : √(2 * π) * tail (-0.482) = √(π / 2) + gaussPartial 0.482 := by
    rw [tail_neg, mul_add, gaussPartial_eq, sqrt_two_pi_eq]
    ring
  have htp := tail_pos (-0.482)
  have hphi : √(2 * π) * phi 0.482 = exp (-(0.482 ^ 2 / 2)) := by
    rw [phi]
    field_simp
  have hI := gaussPartial_sub_le 6 (by norm_num) (x := 0.482) (by norm_num) (by norm_num)
  rw [abs_le] at hI
  have hE := exp_neg_lower (0.482 ^ 2 / 2) (by norm_num) (by norm_num)
  have hval : 0.518 * (1.253315 + gaussPartialTaylor 6 0.482 +
      0.482 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6))) <
      1 - 0.482 ^ 2 / 2 + (0.482 ^ 2 / 2) ^ 2 / 2 - (0.482 ^ 2 / 2) ^ 3 / 6 +
        (0.482 ^ 2 / 2) ^ 4 / 24 - (0.482 ^ 2 / 2) ^ 5 / 120 - (0.482 ^ 2 / 2) ^ 6 * 7 / 4320 := by
    simp only [gaussPartialTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hI2 : gaussPartial 0.482 ≤
      gaussPartialTaylor 6 0.482 + 0.482 ^ 13 / (2 ^ 6 * 13) * (7 / (720 * 6)) := by
    norm_num [Nat.factorial] at hI ⊢
    linarith [hI.2]
  have key : 0.518 * (√(π / 2) + gaussPartial 0.482) < exp (-(0.482 ^ 2 / 2)) := by
    linarith
  have h1 : √(2 * π) * (0.518 * tail (-0.482)) < √(2 * π) * phi 0.482 := by
    rw [hphi, show √(2 * π) * (0.518 * tail (-0.482)) = 0.518 * (√(2 * π) * tail (-0.482)) by
      ring, htail]
    exact key
  have h2 : 0.518 * tail (-0.482) < phi 0.482 := lt_of_mul_lt_mul_left h1 hs.le
  have h3 : 0.518 < phi 0.482 / tail (-0.482) := by
    rw [lt_div_iff₀ htp]
    linarith
  rw [truncMean]
  linarith

end B0049
