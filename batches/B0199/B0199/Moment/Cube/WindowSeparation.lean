module

public import B0199.Moment.Cube.SampleBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

theorem exp_lt_of_pow {a c : ℝ} {n : ℕ} (hc : 0 ≤ c)
    (h : Real.exp (n * a) < c ^ n) : Real.exp a < c := by
  rw [Real.exp_nat_mul] at h
  by_contra hle
  have := pow_le_pow_left₀ hc (le_of_not_gt hle) n
  linarith

theorem exp_one_three_tenths_lt : Real.exp 1.3 < 4 := by
  refine exp_lt_of_pow (n := 10) (by norm_num) ?_
  have e : ((10 : ℕ) : ℝ) * 1.3 = ((13 : ℕ) : ℝ) * 1 := by norm_num
  rw [e, Real.exp_nat_mul]
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 13 < 2.7182818286 ^ 13 := pow_lt_pow_left₀ h h0.le (by norm_num)
    _ < 4 ^ 10 := by norm_num

theorem seven_lt_exp_two : 7 < Real.exp 2 := by
  have e : (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 := by norm_num
  rw [e, Real.exp_nat_mul]
  have h := Real.exp_one_gt_d9
  calc (7 : ℝ) < 2.7182818283 ^ 2 := by norm_num
    _ < Real.exp 1 ^ 2 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)

theorem exp_two_lt : Real.exp 2 < 7.4 := by
  have e : (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 := by norm_num
  rw [e, Real.exp_nat_mul]
  have h := Real.exp_one_lt_d9
  calc Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
    _ < 7.4 := by norm_num

theorem exp_nine_twentieths_lt : Real.exp 0.45 < 1.6 := by
  refine exp_lt_of_pow (n := 20) (by norm_num) ?_
  have e : ((20 : ℕ) : ℝ) * 0.45 = ((9 : ℕ) : ℝ) * 1 := by norm_num
  rw [e, Real.exp_nat_mul]
  have h := Real.exp_one_lt_d9
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
    _ < 1.6 ^ 20 := by norm_num

theorem exp_thirteen_hundredths_lt : Real.exp 0.13 < 1.4 := by
  refine exp_lt_of_pow (n := 10) (by norm_num) ?_
  have e : ((10 : ℕ) : ℝ) * 0.13 = 1.3 := by norm_num
  rw [e]
  calc Real.exp 1.3 < 4 := exp_one_three_tenths_lt
    _ < 1.4 ^ 10 := by norm_num

theorem lt_exp_eleven_twentieths : 1.7 < Real.exp 0.55 := by
  have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.55)
  norm_num at this ⊢
  linarith

theorem not_mem_low_of_prefix {b t : ℝ} (hb : 1 < b) (ht8 : 8 * Real.log b ≤ t)
    (h35 : b ^ (0.35 : ℝ) ≤ t) (h45 : t < b ^ (0.45 : ℝ)) :
    ¬ (0.15 * b ≤ t ∧ t < 0.25 * b) ∧ ¬ (0.6 * b ≤ t ∧ t < 0.7 * b) := by
  have hb0 : 0 < b := by linarith
  set L := Real.log b with hL
  have hL0 : 0 < L := Real.log_pos hb
  have hbL : b = Real.exp L := (Real.exp_log hb0).symm
  rw [Real.rpow_def_of_pos hb0] at h35 h45
  have hE : ∀ x y : ℝ, Real.exp (L * x) * Real.exp (L * y) = Real.exp (L * (x + y)) :=
    fun x y => by rw [← Real.exp_add]; ring_nf
  have p35 := Real.exp_pos (L * 0.35)
  have p45 := Real.exp_pos (L * 0.45)
  have p55 := Real.exp_pos (L * 0.55)
  have p65 := Real.exp_pos (L * 0.65)
  have hb1 : b = Real.exp (L * 0.35) * Real.exp (L * 0.65) := by
    rw [hE, hbL]; norm_num
  have hb2 : b = Real.exp (L * 0.45) * Real.exp (L * 0.55) := by
    rw [hE, hbL]; norm_num
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : 4 < Real.exp (L * 0.65) := by nlinarith
    have a2 : Real.exp (L * 0.55) < 7 := by nlinarith
    have l1 : 2 < L := by
      by_contra hc
      have : Real.exp (L * 0.65) ≤ Real.exp 1.3 := Real.exp_le_exp.mpr (by nlinarith)
      linarith [exp_one_three_tenths_lt]
    have l2 : L < 40 / 11 := by
      by_contra hc
      have : Real.exp 2 ≤ Real.exp (L * 0.55) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [seven_lt_exp_two]
    have : Real.exp (L * 0.45) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by nlinarith)
    linarith [exp_two_lt]
  · rintro ⟨h1, h2⟩
    have a1 : 1.4 < Real.exp (L * 0.65) := by nlinarith
    have a2 : Real.exp (L * 0.55) < 1.7 := by nlinarith
    have l1 : L < 1 := by
      by_contra hc
      have : Real.exp 0.55 ≤ Real.exp (L * 0.55) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [lt_exp_eleven_twentieths]
    have l2 : L < 0.2 := by
      have : Real.exp (L * 0.45) ≤ Real.exp 0.45 := Real.exp_le_exp.mpr (by nlinarith)
      linarith [exp_nine_twentieths_lt]
    have : Real.exp (L * 0.65) ≤ Real.exp 0.13 := Real.exp_le_exp.mpr (by nlinarith)
    linarith [exp_thirteen_hundredths_lt]

theorem cellLevel_ge {H : ℝ} (hb : 1 < Real.log (Real.log H)) {k : ℤ} (hk : 0 ≤ k) :
    8 * Real.log (Real.log (Real.log H)) ≤ cellLevel H k := by
  set b := Real.log (Real.log H)
  have hb0 : 0 < b := by linarith
  have hθ : 1 < 1 + Real.exp (-b ^ 2) := by linarith [Real.exp_pos (-b ^ 2)]
  have hθk : 1 ≤ (1 + Real.exp (-b ^ 2)) ^ k := one_le_zpow₀ hθ.le hk
  have hlog : b ^ 8 ≤ Real.log (Real.exp (b ^ 8) * (1 + Real.exp (-b ^ 2)) ^ k) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have := Real.log_nonneg hθk
    linarith
  have h8 : 0 < b ^ 8 := by positivity
  change 8 * Real.log b ≤ Real.log (Real.log (Real.exp (b ^ 8) * (1 + Real.exp (-b ^ 2)) ^ k))
  calc 8 * Real.log b = Real.log (b ^ 8) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log (Real.log (Real.exp (b ^ 8) * (1 + Real.exp (-b ^ 2)) ^ k)) :=
      Real.log_le_log h8 hlog

end B0199.Moment.Cube
