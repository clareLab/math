module

public import B0172.Normal.Mills
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0172

open MeasureTheory Real Set Finset

theorem integral_sum_exp_neg_sq (n : ℕ) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, ∑ i ∈ range n, (-s ^ 2 / 2) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ range n, (-1 / 2 : ℝ) ^ i / (i.factorial : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1)) := by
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

theorem abs_integral_exp_neg_sq_sub_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 2) :
    |(∫ s in (0 : ℝ)..x, exp (-s ^ 2 / 2)) -
        ∑ i ∈ range n, (-1 / 2 : ℝ) ^ i / (i.factorial : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1))| ≤
      x ^ (2 * n + 1) / (2 ^ n * (2 * n + 1)) * ((n.succ : ℝ) / (n.factorial * n)) := by
  rw [← integral_sum_exp_neg_sq, ← intervalIntegral.integral_sub (by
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

theorem sqrt_two_pi_eq : √(2 * π) = 2 * √(π / 2) := by
  rw [show 2 * π = 4 * (π / 2) by ring, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_pi_div_two_bounds : (1.253314 : ℝ) < √(π / 2) ∧ √(π / 2) < 1.253315 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

theorem exp_lower_of_nonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 - x ^ 6 * 7 / 4320 ≤ exp x := by
  have h : |x| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have := Real.exp_bound h (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg h0] at this
  rw [abs_le] at this
  norm_num at this
  linarith [this.1]

theorem exp_neg_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 - x ^ 6 * 7 / 4320 ≤ exp (-x) ∧
      exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 * 7 / 4320 := by
  have h : |-x| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have := Real.exp_bound h (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg h0] at this
  rw [abs_le] at this
  norm_num at this
  constructor
  · linarith [this.1]
  · linarith [this.2]

theorem one_sub_normalCdf_eq (t : ℝ) :
    1 - normalCdf t = (√(π / 2) - ∫ s in (0 : ℝ)..t, exp (-s ^ 2 / 2)) / (2 * √(π / 2)) := by
  have hK : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
  have h : ∫ x in (0 : ℝ)..t, phi x =
      (√(2 * π))⁻¹ * ∫ s in (0 : ℝ)..t, exp (-s ^ 2 / 2) := by
    simp only [phi]
    rw [intervalIntegral.integral_const_mul]
  rw [normalCdf_eq, h, sqrt_two_pi_eq]
  field_simp
  ring

theorem phi_eq_div (t : ℝ) : phi t = exp (-t ^ 2 / 2) / (2 * √(π / 2)) := by
  rw [phi, sqrt_two_pi_eq, inv_mul_eq_div]

theorem le_one_sub_normalCdf (s : ℝ) :
    884 / 1000 * (4 / 9 * exp (-s ^ 2)) ≤ 1 - normalCdf s := by
  have hIb := abs_integral_exp_neg_sq_sub_le 6 (by norm_num) (x := 3 / 5) (by norm_num)
    (by norm_num)
  obtain ⟨hK1, hK2⟩ := sqrt_pi_div_two_bounds
  have htail := one_sub_normalCdf_eq (3 / 5)
  have hphi := phi_eq_div (3 / 5)
  set K := √(π / 2) with hKdef
  set I := ∫ s in (0 : ℝ)..3 / 5, exp (-s ^ 2 / 2) with hI
  set E := exp (-(3 / 5 : ℝ) ^ 2 / 2) with hEdef
  rw [abs_le] at hIb
  norm_num [Finset.sum_range_succ, Nat.factorial] at hIb
  obtain ⟨hI1, hI2⟩ := hIb
  have hKpos : 0 < K := by linarith
  have hDl : 0.68745 ≤ K - I := by linarith
  have hEe : E = exp (-((3 / 5 : ℝ) ^ 2 / 2)) := by
    rw [hEdef]
    congr 1
    ring
  have hEb := exp_neg_bounds ((3 / 5 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
  rw [← hEe] at hEb
  have hEl : 0.83527 ≤ E := le_trans (by norm_num) hEb.1
  have hEu : E ≤ 0.835271 := le_trans hEb.2 (by norm_num)
  have hDpos : 0 < K - I := by linarith
  have hc : phi (3 / 5) / (1 - normalCdf (3 / 5)) = E / (K - I) := by
    have hK0 : K ≠ 0 := hKpos.ne'
    have hD0 : K - I ≠ 0 := hDpos.ne'
    rw [hphi, htail]
    field_simp
  have hcu : E / (K - I) ≤ 1.2151 := by
    rw [div_le_iff₀ hDpos]
    linarith
  have hcl : 1.1849 ≤ E / (K - I) := by
    rw [le_div_iff₀ hDpos]
    linarith
  have hδ : (6 / 5 - E / (K - I)) ^ 2 ≤ 0.00022801 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ E / (K - I) - 1.1849 by linarith)
      (show (0 : ℝ) ≤ 1.2151 - E / (K - I) by linarith)]
  have hexp : 1.43332 ≤ exp (9 / 25) :=
    le_trans (by norm_num) (exp_lower_of_nonneg (9 / 25) (by norm_num) (by norm_num))
  have hP : 0.27425 ≤ (K - I) / (2 * K) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hY : 1.43332 * (1 - 0.00022801 / 2) ≤
      exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2) :=
    mul_le_mul hexp (by linarith) (by norm_num) (exp_pos _).le
  have hZ : 0.27425 * (1.43332 * (1 - 0.00022801 / 2)) ≤
      (K - I) / (2 * K) * (exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2)) :=
    mul_le_mul hP hY (by norm_num) (div_nonneg hDpos.le (by linarith))
  have hq : exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2) * exp (-s ^ 2) ≤
      exp (-(E / (K - I)) * (s - 3 / 5) - (s - 3 / 5) ^ 2 / 2) := by
    have h1 : 1 - (6 / 5 - E / (K - I)) ^ 2 / 2 ≤ exp (-((6 / 5 - E / (K - I)) ^ 2 / 2)) := by
      linarith [add_one_le_exp (-((6 / 5 - E / (K - I)) ^ 2 / 2))]
    have h2 : 9 / 25 - (6 / 5 - E / (K - I)) ^ 2 / 2 - s ^ 2 ≤
        -(E / (K - I)) * (s - 3 / 5) - (s - 3 / 5) ^ 2 / 2 := by
      nlinarith [sq_nonneg (s - 3 / 5 + (6 / 5 - E / (K - I)))]
    calc exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2) * exp (-s ^ 2)
        ≤ exp (9 / 25) * exp (-((6 / 5 - E / (K - I)) ^ 2 / 2)) * exp (-s ^ 2) := by
          gcongr
      _ = exp (9 / 25 - (6 / 5 - E / (K - I)) ^ 2 / 2 - s ^ 2) := by
          rw [← exp_add, ← exp_add]
          congr 1
      _ ≤ _ := exp_le_exp.2 h2
  have hmain := mul_exp_le_one_sub_normalCdf s (3 / 5)
  rw [hc, htail] at hmain
  have hC : (884 / 1000 * (4 / 9) : ℝ) ≤ 0.27425 * (1.43332 * (1 - 0.00022801 / 2)) := by
    norm_num
  have hX := exp_pos (-s ^ 2)
  calc 884 / 1000 * (4 / 9 * exp (-s ^ 2))
      ≤ 0.27425 * (1.43332 * (1 - 0.00022801 / 2)) * exp (-s ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hC hX.le]
    _ ≤ (K - I) / (2 * K) * (exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2)) *
          exp (-s ^ 2) := mul_le_mul_of_nonneg_right hZ hX.le
    _ = (K - I) / (2 * K) *
          (exp (9 / 25) * (1 - (6 / 5 - E / (K - I)) ^ 2 / 2) * exp (-s ^ 2)) := by ring
    _ ≤ (K - I) / (2 * K) * exp (-(E / (K - I)) * (s - 3 / 5) - (s - 3 / 5) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg hDpos.le (by linarith))
    _ ≤ 1 - normalCdf s := hmain

end B0172
