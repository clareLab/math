module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Complex MeasureTheory

namespace Selberg.ShortPrimes

def trap (A B x : ℝ) : ℝ := max 0 (min 1 (min ((2 * x - A) / A) ((2 * B - x) / B)))

theorem trap_nonneg (A B x : ℝ) : 0 ≤ trap A B x := le_max_left _ _

theorem continuous_trap (A B : ℝ) : Continuous (trap A B) := by
  unfold trap
  fun_prop

theorem trap_eq_one {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx1 : A ≤ x) (hx2 : x ≤ B) :
    trap A B x = 1 := by
  have hB : 0 < B := hA.trans_le hAB
  have h1 : 1 ≤ (2 * x - A) / A := by rw [le_div_iff₀ hA]; linarith
  have h2 : 1 ≤ (2 * B - x) / B := by rw [le_div_iff₀ hB]; linarith
  unfold trap
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem trap_eq_piece1 {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx1 : A / 2 ≤ x) (hx2 : x ≤ A) :
    trap A B x = (2 * x - A) / A := by
  have hB : 0 < B := hA.trans_le hAB
  have h1 : (2 * x - A) / A ≤ 1 := by rw [div_le_iff₀ hA]; linarith
  have h0 : 0 ≤ (2 * x - A) / A := div_nonneg (by linarith) hA.le
  have h2 : 1 ≤ (2 * B - x) / B := by rw [le_div_iff₀ hB]; linarith
  unfold trap
  rw [min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]

theorem trap_eq_piece3 {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx1 : B ≤ x) (hx2 : x ≤ 2 * B) :
    trap A B x = (2 * B - x) / B := by
  have hB : 0 < B := hA.trans_le hAB
  have h1 : (2 * B - x) / B ≤ 1 := by rw [div_le_iff₀ hB]; linarith
  have h0 : 0 ≤ (2 * B - x) / B := div_nonneg (by linarith) hB.le
  have h2 : 1 ≤ (2 * x - A) / A := by rw [le_div_iff₀ hA]; linarith
  unfold trap
  rw [min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]

theorem cpow_succ_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (s + 1) = x * (x : ℂ) ^ s := by
  rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one, mul_comm]

theorem integral_linear_cpow {p q a b : ℝ} (hp : 0 < p) (hpq : p ≤ q) (s : ℂ) (hs : s.re = 0) :
    ∫ x in p..q, ((a * x + b : ℝ) : ℂ) * (x : ℂ) ^ s =
      a * (q * (q : ℂ) ^ (s + 1) - p * (p : ℂ) ^ (s + 1)) / (s + 2) +
        b * ((q : ℂ) ^ (s + 1) - (p : ℂ) ^ (s + 1)) / (s + 1) := by
  have hcongr : Set.EqOn (fun x : ℝ => ((a * x + b : ℝ) : ℂ) * (x : ℂ) ^ s)
      (fun x : ℝ => (a : ℂ) * (x : ℂ) ^ (s + 1) + (b : ℂ) * (x : ℂ) ^ s) (Set.uIcc p q) := by
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    have hx0 : 0 < x := hp.trans_le hx.1
    simp only
    rw [cpow_succ_of_pos hx0]
    push_cast
    ring
  have hnot : (0 : ℝ) ∉ Set.uIcc p q := by
    rw [Set.uIcc_of_le hpq]
    intro h
    linarith [h.1]
  have i1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s + 1)) volume p q :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hnot)
  have i2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ s) volume p q :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hnot)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add (i1.const_mul _)
    (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by simp [hs])), integral_cpow (Or.inl (by simp [hs]))]
  rw [cpow_succ_of_pos (hp.trans_le hpq) (s + 1), cpow_succ_of_pos hp (s + 1),
    show s + 1 + 1 = s + 2 by ring]
  ring

theorem integral_trap_cpow {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (s : ℂ) (hs : s.re = 0) :
    ∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ s =
      -(2 * (A : ℂ) ^ (s + 1) - ((A / 2 : ℝ) : ℂ) ^ (s + 1) - 2 * ((2 * B : ℝ) : ℂ) ^ (s + 1) +
        (B : ℂ) ^ (s + 1)) / ((s + 1) * (s + 2)) := by
  have hB : 0 < B := hA.trans_le hAB
  have hcont : ∀ p q : ℝ, 0 < p → p ≤ q →
      IntervalIntegrable (fun x : ℝ => (trap A B x : ℂ) * (x : ℂ) ^ s) volume p q := by
    intro p q hp hpq
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuous_ofReal.comp (continuous_trap A B)).continuousOn).mul ?_
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    exact (continuousAt_ofReal_cpow_const x s
      (Or.inr (hp.trans_le hx.1).ne')).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := A) (hcont _ _ (by positivity)
    (by linarith)) (hcont _ _ (by positivity) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (a := A) (b := B) (hcont _ _ hA hAB)
      (hcont _ _ hB (by linarith))]
  have e1 : ∫ x in A / 2..A, (trap A B x : ℂ) * (x : ℂ) ^ s =
      ∫ x in A / 2..A, (((2 / A) * x + (-1) : ℝ) : ℂ) * (x : ℂ) ^ s := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [trap_eq_piece1 hA hAB hx.1 hx.2]
    congr 2
    field_simp
    ring
  have e2 : ∫ x in A..B, (trap A B x : ℂ) * (x : ℂ) ^ s =
      ∫ x in A..B, ((0 * x + 1 : ℝ) : ℂ) * (x : ℂ) ^ s := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hAB] at hx
    rw [trap_eq_one hA hAB hx.1 hx.2]
    norm_num
  have e3 : ∫ x in B..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ s =
      ∫ x in B..2 * B, (((-1 / B) * x + 2 : ℝ) : ℂ) * (x : ℂ) ^ s := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [trap_eq_piece3 hA hAB hx.1 hx.2]
    congr 2
    field_simp
    ring
  rw [e1, e2, e3, integral_linear_cpow (by positivity) (by linarith) s hs,
    integral_linear_cpow hA hAB s hs, integral_linear_cpow hB (by linarith) s hs]
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hs2 : s + 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  push_cast
  field_simp
  ring

theorem norm_integral_trap_cpow_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (τ : ℝ) :
    ‖∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ ((τ : ℂ) * I)‖ ≤ 8 * B / (1 + τ ^ 2) := by
  have hB : 0 < B := hA.trans_le hAB
  set s : ℂ := (τ : ℂ) * I with hs_def
  have hs : s.re = 0 := by simp [hs_def]
  have hs1re : (s + 1).re = 1 := by simp [hs]
  rw [integral_trap_cpow hA hAB s hs, norm_div, norm_neg, norm_mul]
  have hn : ∀ p : ℝ, 0 < p → ‖(p : ℂ) ^ (s + 1)‖ = p := by
    intro p hp
    rw [norm_cpow_eq_rpow_re_of_pos hp, hs1re, Real.rpow_one]
  have hP : ‖2 * (A : ℂ) ^ (s + 1) - ((A / 2 : ℝ) : ℂ) ^ (s + 1) -
      2 * ((2 * B : ℝ) : ℂ) ^ (s + 1) + (B : ℂ) ^ (s + 1)‖ ≤ 8 * B := by
    have t1 := norm_add_le (2 * (A : ℂ) ^ (s + 1) - ((A / 2 : ℝ) : ℂ) ^ (s + 1) -
      2 * ((2 * B : ℝ) : ℂ) ^ (s + 1)) ((B : ℂ) ^ (s + 1))
    have t2 := norm_sub_le (2 * (A : ℂ) ^ (s + 1) - ((A / 2 : ℝ) : ℂ) ^ (s + 1))
      (2 * ((2 * B : ℝ) : ℂ) ^ (s + 1))
    have t3 := norm_sub_le (2 * (A : ℂ) ^ (s + 1)) (((A / 2 : ℝ) : ℂ) ^ (s + 1))
    rw [norm_mul, hn A hA, hn _ (by positivity : (0 : ℝ) < A / 2), Complex.norm_ofNat] at t3
    rw [norm_mul, hn _ (by positivity : (0 : ℝ) < 2 * B), Complex.norm_ofNat] at t2
    rw [hn B hB] at t1
    linarith
  have hsq1 : ‖s + 1‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hs_def]
    ring
  have hsq2 : ‖s + 2‖ ^ 2 = 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hs_def]
    ring
  have hle : ‖s + 1‖ ≤ ‖s + 2‖ := by
    have : ‖s + 1‖ ^ 2 ≤ ‖s + 2‖ ^ 2 := by rw [hsq1, hsq2]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hden : 1 + τ ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    rw [← hsq1, sq]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  calc _ ≤ 8 * B / (‖s + 1‖ * ‖s + 2‖) :=
        div_le_div_of_nonneg_right hP (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 8 * B / (1 + τ ^ 2) := div_le_div_of_nonneg_left (by positivity) hpos hden

end Selberg.ShortPrimes
