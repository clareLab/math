module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

open Finset Metric

namespace Selberg.MainFinish

theorem geom_term_le {u : ℕ → ℂ} {C R r : ℝ} (hu : ∀ n, ‖u n‖ ≤ C * R ^ n) (_hr : 0 ≤ r)
    {y : ℂ} (hy : ‖y‖ ≤ r) (n : ℕ) : ‖u n * y ^ n‖ ≤ C * (r * R) ^ n := by
  have hC : 0 ≤ C * R ^ n := (norm_nonneg _).trans (hu n)
  rw [norm_mul, norm_pow, mul_pow, mul_comm (r ^ n), ← mul_assoc]
  exact mul_le_mul (hu n) (pow_le_pow_left₀ (norm_nonneg _) hy n) (by positivity) hC

theorem geom_summable {u : ℕ → ℂ} {C R r : ℝ} (hR : 0 < R) (hu : ∀ n, ‖u n‖ ≤ C * R ^ n)
    (hr : 0 ≤ r) (hrR : r * R < 1) {y : ℂ} (hy : ‖y‖ ≤ r) :
    Summable fun n => ‖u n * y ^ n‖ :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (geom_term_le hu hr hy)
    ((summable_geometric_of_lt_one (by positivity) hrR).mul_left C)

theorem deriv_term_le {u : ℕ → ℂ} {C R r : ℝ} (hu : ∀ n, ‖u n‖ ≤ C * R ^ n) (hr : 0 < r)
    {y : ℂ} (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖(n : ℂ) * u n * y ^ (n - 1)‖ ≤ C / r * ((n : ℝ) * (r * R) ^ n) := by
  cases n with
  | zero => simp
  | succ k =>
    have hC : 0 ≤ C * R ^ (k + 1) := (norm_nonneg _).trans (hu _)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.add_sub_cancel]
    calc ((k + 1 : ℕ) : ℝ) * ‖u (k + 1)‖ * ‖y‖ ^ k ≤ ((k + 1 : ℕ) : ℝ) * (C * R ^ (k + 1)) * r ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hu _) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hy k) (by positivity) (by positivity)
      _ = C / r * (((k + 1 : ℕ) : ℝ) * (r * R) ^ (k + 1)) := by
          field_simp
          ring

theorem deriv_summable {u : ℕ → ℂ} {C R r : ℝ} (hR : 0 < R) (hu : ∀ n, ‖u n‖ ≤ C * R ^ n)
    (hr : 0 < r) (hrR : r * R < 1) {y : ℂ} (hy : ‖y‖ ≤ r) :
    Summable fun n : ℕ => ‖(n : ℂ) * u n * y ^ (n - 1)‖ := by
  have hq : ‖r * R‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hrR
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (C / r)
  simp only [pow_one] at hs
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (deriv_term_le hu hr hy) hs

theorem hasDerivAt_powerSeries {u : ℕ → ℂ} {C R r : ℝ} (hR : 0 < R)
    (hu : ∀ n, ‖u n‖ ≤ C * R ^ n) (hr : 0 < r) (hrR : r * R < 1) {y : ℂ} (hy : ‖y‖ < r) :
    HasDerivAt (fun z => ∑' n, u n * z ^ n) (∑' n : ℕ, (n : ℂ) * u n * y ^ (n - 1)) y := by
  have hq : ‖r * R‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hrR
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (C / r)
  simp only [pow_one] at hs
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n z => u n * z ^ n)
    (g' := fun n z => (n : ℂ) * u n * z ^ (n - 1)) hs isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (fun n z _ => ?_) (fun n z hz => ?_)
    (mem_ball_self hr) ?_ (mem_ball_zero_iff.mpr hy)
  · have := (hasDerivAt_pow n z).const_mul (u n)
    convert this using 1
    ring
  · exact deriv_term_le hu hr (mem_ball_zero_iff.mp hz).le n
  · exact (geom_summable hR hu hr.le hrR (by simp [hr.le])).of_norm

theorem tsum_powerSeries_zero (u : ℕ → ℂ) : ∑' n, u n * (0 : ℂ) ^ n = u 0 := by
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero, mul_one]

theorem deriv_shift {u : ℕ → ℂ} {C R r : ℝ} (hR : 0 < R) (hu : ∀ n, ‖u n‖ ≤ C * R ^ n)
    (hr : 0 < r) (hrR : r * R < 1) {y : ℂ} (hy : ‖y‖ ≤ r) :
    ∑' n : ℕ, (n : ℂ) * u n * y ^ (n - 1) = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * u (n + 1) * y ^ n := by
  rw [(deriv_summable hR hu hr hrR hy).of_norm.tsum_eq_zero_add]
  simp

theorem local_exp {u v : ℕ → ℂ} {C R : ℝ} (hR : 0 < R) (hu : ∀ n, ‖u n‖ ≤ C * R ^ n)
    (hv : ∀ n, ‖v n‖ ≤ C * R ^ n) (hu0 : u 0 = 1) (hv0 : v 0 = 0)
    (hrec : ∀ n, ((n + 1 : ℕ) : ℂ) * u (n + 1) =
      ∑ x ∈ antidiagonal n, ((x.1 + 1 : ℕ) : ℂ) * v (x.1 + 1) * u x.2)
    {z : ℂ} (hz : ‖z‖ < R⁻¹) :
    HasSum (fun n => u n * z ^ n) (Complex.exp (∑' n, v n * z ^ n)) := by
  let F : ℂ → ℂ := fun y => ∑' n, u n * y ^ n
  let V : ℂ → ℂ := fun y => ∑' n, v n * y ^ n
  let G : ℂ → ℂ := fun y => F y * Complex.exp (-V y)
  have hderiv : ∀ y ∈ ball (0 : ℂ) R⁻¹, HasDerivAt G 0 y := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    set r := (‖y‖ + R⁻¹) / 2
    have hr : 0 < r := by have := norm_nonneg y; positivity
    have hyr : ‖y‖ < r := by simp only [r]; linarith
    have hrR : r * R < 1 := by
      have : r < R⁻¹ := by simp only [r]; linarith
      calc r * R < R⁻¹ * R := mul_lt_mul_of_pos_right this hR
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hF := hasDerivAt_powerSeries hR hu hr hrR hyr
    have hV := hasDerivAt_powerSeries hR hv hr hrR hyr
    have hid : ∑' n : ℕ, (n : ℂ) * u n * y ^ (n - 1) =
        (∑' n : ℕ, (n : ℂ) * v n * y ^ (n - 1)) * F y := by
      rw [deriv_shift hR hu hr hrR hyr.le, deriv_shift hR hv hr hrR hyr.le]
      have h1 : Summable fun n => ‖((n + 1 : ℕ) : ℂ) * v (n + 1) * y ^ n‖ := by
        have := (summable_nat_add_iff 1).mpr (deriv_summable hR hv hr hrR hyr.le)
        simpa using this
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1
        (geom_summable hR hu hr.le hrR hyr.le)]
      congr 1
      funext n
      rw [hrec n, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_antidiagonal] at hx
      rw [← hx, pow_add]
      ring
    have hG := hF.mul (hV.neg.cexp)
    convert hG using 1
    rw [hid]
    ring
  have hdiff : DifferentiableOn ℂ G (ball (0 : ℂ) R⁻¹) :=
    fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv G) 0 (ball (0 : ℂ) R⁻¹) := fun y hy => (hderiv y hy).deriv
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R⁻¹).isPreconnected
    hdiff hzero (mem_ball_zero_iff.mpr hz) (mem_ball_self (inv_pos.mpr hR))
  have hG0 : G 0 = 1 := by
    simp only [G, F, V, tsum_powerSeries_zero, hu0, hv0, neg_zero, Complex.exp_zero, mul_one]
  rw [hG0] at hconst
  have hFz : F z = Complex.exp (V z) := by
    have h := congrArg (fun t => t * Complex.exp (V z)) hconst
    simp only [G, one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      mul_one] at h
    exact h
  have hsum : Summable fun n => u n * z ^ n := by
    set r := (‖z‖ + R⁻¹) / 2
    have hr : 0 ≤ r := by have := norm_nonneg z; positivity
    have hzr : ‖z‖ ≤ r := by simp only [r]; linarith
    have hrR : r * R < 1 := by
      have : r < R⁻¹ := by simp only [r]; linarith
      calc r * R < R⁻¹ * R := mul_lt_mul_of_pos_right this hR
        _ = 1 := inv_mul_cancel₀ hR.ne'
    exact (geom_summable hR hu hr hrR hzr).of_norm
  have := hsum.hasSum
  rw [show (∑' n, u n * z ^ n) = F z from rfl, hFz] at this
  exact this

end Selberg.MainFinish
