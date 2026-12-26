module

public import B0129.NormalBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace B0129

open MeasureTheory Real Set
open B0070
open scoped Interval

theorem abs_sub_le_of_mem_uIoc {b h t : ℝ} (ht : t ∈ Ι b (b + h)) : |t - b| ≤ |h| := by
  have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
  simpa using this

theorem sq_sub_le_of_mem_uIoc {b h t : ℝ} (ht : t ∈ Ι b (b + h)) : (t - b) ^ 2 ≤ h ^ 2 := by
  rw [← sq_abs (t - b), ← sq_abs h]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_uIoc ht) 2

theorem integral_mul_sub (a b h : ℝ) : ∫ t in b..b + h, a * (t - b) = a * h ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc b (b + h), HasDerivAt (fun t ↦ a * ((t - b) * (t - b)) / 2)
      (a * (t - b)) t := by
    intro t _
    have := ((((hasDerivAt_id' t).sub_const b).mul ((hasDerivAt_id' t).sub_const b)).const_mul
      a).div_const 2
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ a * (t - b)).intervalIntegrable _ _)]
  ring

theorem abs_integral_sub_mul_sq_le {m : ℝ → ℝ} (hm : Continuous m) {a L b : ℝ}
    (hL : ∀ t, |m t - a * (t - b)| ≤ L * (t - b) ^ 2) (h : ℝ) :
    |(∫ t in b..b + h, m t) - a * h ^ 2 / 2| ≤ L * |h| ^ 3 := by
  have hL0 : 0 ≤ L := by
    have h1 := hL (b + 1)
    simp only [add_sub_cancel_left, one_pow, mul_one] at h1
    linarith [abs_nonneg (m (b + 1) - a)]
  have hi1 : IntervalIntegrable m volume b (b + h) := hm.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ a * (t - b)) volume b (b + h) :=
    (by fun_prop : Continuous fun t : ℝ ↦ a * (t - b)).intervalIntegrable _ _
  rw [← integral_mul_sub a b h, ← intervalIntegral.integral_sub hi1 hi2]
  have hb : ∀ t ∈ Ι b (b + h), ‖m t - a * (t - b)‖ ≤ L * h ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact (hL t).trans (mul_le_mul_of_nonneg_left (sq_sub_le_of_mem_uIoc ht) hL0)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, add_sub_cancel_left] at this
  calc _ ≤ L * h ^ 2 * |h| := this
    _ = L * |h| ^ 3 := by rw [← sq_abs h]; ring

theorem hasDerivAt_neg_mul_phi (t : ℝ) :
    HasDerivAt (fun t ↦ -(t * phi t)) ((t ^ 2 - 1) * phi t) t := by
  have := ((hasDerivAt_id' t).mul (hasDerivAt_phi t)).neg
  exact this.congr_deriv (by ring)

theorem abs_sq_sub_one_mul_phi_le (t : ℝ) : |(t ^ 2 - 1) * phi t| ≤ phi 0 := by
  have h1 : |t ^ 2 - 1| ≤ exp (t ^ 2 / 2) := by
    have := quadratic_le_exp_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t ^ 2 - 2), sq_nonneg t]
  have h2 : exp ((0 ^ 2 - t ^ 2) / 2) * exp (t ^ 2 / 2) = 1 := by
    rw [← exp_add, show (0 ^ 2 - t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, exp_zero]
  rw [abs_mul, abs_of_pos (phi_pos t), phi_eq_mul_exp 0 t]
  have h3 := exp_pos ((0 ^ 2 - t ^ 2) / 2)
  have h4 := phi_pos 0
  calc |t ^ 2 - 1| * (phi 0 * exp ((0 ^ 2 - t ^ 2) / 2))
      ≤ exp (t ^ 2 / 2) * (phi 0 * exp ((0 ^ 2 - t ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = phi 0 * (exp ((0 ^ 2 - t ^ 2) / 2) * exp (t ^ 2 / 2)) := by ring
    _ = phi 0 := by rw [h2, mul_one]

theorem abs_normalCdf_sub_taylor_le (b h : ℝ) :
    |normalCdf (b + h) - normalCdf b - phi b * h + b * phi b * h ^ 2 / 2| ≤
      phi 0 * |h| ^ 3 := by
  have hL : ∀ t, |(phi t - phi b) - (-(b * phi b)) * (t - b)| ≤ phi 0 * (t - b) ^ 2 := by
    intro t
    have := abs_sub_sub_mul_le (g := phi) (g' := fun t ↦ -(t * phi t))
      (g'' := fun t ↦ (t ^ 2 - 1) * phi t) (L := phi 0) hasDerivAt_phi hasDerivAt_neg_mul_phi
      abs_sq_sub_one_mul_phi_le b (t - b)
    rwa [add_sub_cancel] at this
  have hm : Continuous fun t ↦ phi t - phi b := continuous_phi.sub continuous_const
  have h1 := abs_integral_sub_mul_sq_le hm hL h
  have hd : ∀ t ∈ uIcc b (b + h), HasDerivAt (fun t ↦ normalCdf t - phi b * t)
      (phi t - phi b) t := by
    intro t _
    have := (hasDerivAt_normalCdf t).sub ((hasDerivAt_id' t).const_mul (phi b))
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hm.intervalIntegrable _ _)] at h1
  have e : normalCdf (b + h) - phi b * (b + h) - (normalCdf b - phi b * b) -
      -(b * phi b) * h ^ 2 / 2 =
      normalCdf (b + h) - normalCdf b - phi b * h + b * phi b * h ^ 2 / 2 := by ring
  rwa [e] at h1

theorem abs_integral_normalCdf_sub_mul_phi_le (κ z b h : ℝ) :
    |(∫ t in b..b + h, (normalCdf (z + κ * (t - b)) - normalCdf z) * phi t) -
        κ * phi z * phi b * h ^ 2 / 2| ≤ (κ ^ 2 + |κ|) * |h| ^ 3 := by
  have hm : Continuous fun t ↦ (normalCdf (z + κ * (t - b)) - normalCdf z) * phi t :=
    ((continuous_normalCdf.comp (by fun_prop)).sub continuous_const).mul continuous_phi
  refine abs_integral_sub_mul_sq_le hm (fun t ↦ ?_) h
  have e : (normalCdf (z + κ * (t - b)) - normalCdf z) * phi t - κ * phi z * phi b * (t - b) =
      (normalCdf (z + κ * (t - b)) - normalCdf z - phi z * (κ * (t - b))) * phi t +
        phi z * κ * (t - b) * (phi t - phi b) := by ring
  rw [e]
  have h1 := abs_normalCdf_sub_sub_le z (κ * (t - b))
  have h2 := abs_phi_sub_le t b
  have h3 := phi_le_one t
  have h4 := phi_le_one z
  have h5 := phi_pos t
  have h6 := phi_pos z
  have a1 : |(normalCdf (z + κ * (t - b)) - normalCdf z - phi z * (κ * (t - b))) * phi t| ≤
      κ ^ 2 * (t - b) ^ 2 := by
    rw [abs_mul, abs_of_pos h5]
    calc _ ≤ (κ * (t - b)) ^ 2 * 1 := mul_le_mul h1 h3 h5.le (sq_nonneg _)
      _ = κ ^ 2 * (t - b) ^ 2 := by ring
  have a2 : |phi z * κ * (t - b) * (phi t - phi b)| ≤ |κ| * (t - b) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos h6]
    have h7 : |t - b| * |phi t - phi b| ≤ |t - b| * |t - b| :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    calc phi z * |κ| * |t - b| * |phi t - phi b| = phi z * |κ| * (|t - b| * |phi t - phi b|) := by
          ring
      _ ≤ 1 * |κ| * (|t - b| * |t - b|) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)) h7
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = |κ| * (t - b) ^ 2 := by rw [abs_mul_abs_self]; ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ κ ^ 2 * (t - b) ^ 2 + |κ| * (t - b) ^ 2 := add_le_add a1 a2
    _ = (κ ^ 2 + |κ|) * (t - b) ^ 2 := by ring

theorem sq_mul_le_cube_add_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 * y ≤ x ^ 3 + y ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (add_nonneg hx hy), mul_nonneg hx (sq_nonneg y)]

theorem abs_integral_normalCdf_sub_normalCdf_le {s : ℝ} (hs : 0 < s) (ρ b h₁ h₂ : ℝ) :
    |(∫ t in b..b + h₂, (normalCdf ((ρ * t - b) / s) - normalCdf ((ρ * t - (b + h₁)) / s)) *
        phi t) - phi b * phi ((ρ * b - b) / s) / s * h₁ * h₂| ≤
      (1 / s ^ 2 + (1 + |ρ| / s) / s) * (|h₁| ^ 3 + |h₂| ^ 3) := by
  set c₀ := phi b * phi ((ρ * b - b) / s) / s * h₁
  set C₀ := h₁ ^ 2 / s ^ 2 + (1 + |ρ| / s) / s * |h₁| * |h₂|
  have hn : Continuous fun t ↦
      (normalCdf ((ρ * t - b) / s) - normalCdf ((ρ * t - (b + h₁)) / s)) * phi t :=
    (((continuous_normalCdf.comp (by fun_prop)).sub
      (continuous_normalCdf.comp (by fun_prop)))).mul continuous_phi
  have hb : ∀ t ∈ Ι b (b + h₂),
      ‖(normalCdf ((ρ * t - b) / s) - normalCdf ((ρ * t - (b + h₁)) / s)) * phi t - c₀‖ ≤
        C₀ := by
    intro t ht
    rw [Real.norm_eq_abs]
    have htb := abs_sub_le_of_mem_uIoc ht
    have e : (normalCdf ((ρ * t - b) / s) - normalCdf ((ρ * t - (b + h₁)) / s)) * phi t - c₀ =
        -(normalCdf ((ρ * t - (b + h₁)) / s) - normalCdf ((ρ * t - b) / s) +
          phi ((ρ * t - b) / s) / s * h₁) * phi t +
        h₁ / s * (phi ((ρ * t - b) / s) * phi t - phi ((ρ * b - b) / s) * phi b) := by
      simp only [c₀]
      ring
    rw [e]
    have k1 := abs_normalCdf_sub_div_sub_le (ρ * t) hs b h₁
    have k2 := abs_phi_sub_le ((ρ * t - b) / s) ((ρ * b - b) / s)
    have k3 := abs_phi_sub_le t b
    have ew : (ρ * t - b) / s - (ρ * b - b) / s = ρ / s * (t - b) := by ring
    rw [ew, abs_mul, abs_div, abs_of_pos hs] at k2
    have p1 := phi_le_one t
    have p2 := phi_le_one ((ρ * b - b) / s)
    have p3 := phi_pos t
    have p4 := phi_pos ((ρ * b - b) / s)
    have p5 := phi_pos ((ρ * t - b) / s)
    have p6 := phi_le_one ((ρ * t - b) / s)
    have a1 : |-(normalCdf ((ρ * t - (b + h₁)) / s) - normalCdf ((ρ * t - b) / s) +
        phi ((ρ * t - b) / s) / s * h₁) * phi t| ≤ h₁ ^ 2 / s ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos p3]
      calc _ ≤ h₁ ^ 2 / s ^ 2 * 1 := mul_le_mul k1 p1 p3.le (by positivity)
        _ = h₁ ^ 2 / s ^ 2 := mul_one _
    have a2 : |phi ((ρ * t - b) / s) * phi t - phi ((ρ * b - b) / s) * phi b| ≤
        (1 + |ρ| / s) * |h₂| := by
      have e2 : phi ((ρ * t - b) / s) * phi t - phi ((ρ * b - b) / s) * phi b =
          (phi ((ρ * t - b) / s) - phi ((ρ * b - b) / s)) * phi t +
            phi ((ρ * b - b) / s) * (phi t - phi b) := by ring
      rw [e2]
      have q1 : |(phi ((ρ * t - b) / s) - phi ((ρ * b - b) / s)) * phi t| ≤ |ρ| / s * |t - b| := by
        rw [abs_mul, abs_of_pos p3]
        calc _ ≤ |ρ| / s * |t - b| * 1 := mul_le_mul k2 p1 p3.le (by positivity)
          _ = _ := mul_one _
      have q2 : |phi ((ρ * b - b) / s) * (phi t - phi b)| ≤ |t - b| := by
        rw [abs_mul, abs_of_pos p4]
        calc _ ≤ 1 * |t - b| := mul_le_mul p2 k3 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have q3 : 0 ≤ |ρ| / s := by positivity
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ |ρ| / s * |t - b| + |t - b| := add_le_add q1 q2
        _ = (1 + |ρ| / s) * |t - b| := by ring
        _ ≤ (1 + |ρ| / s) * |h₂| := mul_le_mul_of_nonneg_left htb (by positivity)
    have a3 : |h₁ / s * (phi ((ρ * t - b) / s) * phi t - phi ((ρ * b - b) / s) * phi b)| ≤
        (1 + |ρ| / s) / s * |h₁| * |h₂| := by
      rw [abs_mul, abs_div, abs_of_pos hs]
      calc |h₁| / s * |phi ((ρ * t - b) / s) * phi t - phi ((ρ * b - b) / s) * phi b|
          ≤ |h₁| / s * ((1 + |ρ| / s) * |h₂|) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = (1 + |ρ| / s) / s * |h₁| * |h₂| := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ h₁ ^ 2 / s ^ 2 + (1 + |ρ| / s) / s * |h₁| * |h₂| := add_le_add a1 a3
  have hc : IntervalIntegrable (fun _ ↦ c₀) volume b (b + h₂) := intervalIntegrable_const
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub (hn.intervalIntegrable _ _) hc, intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left, Real.norm_eq_abs] at hI
  have ha := abs_nonneg h₁
  have hb' := abs_nonneg h₂
  have k4 := sq_mul_le_cube_add_cube ha hb'
  have k5 := sq_mul_le_cube_add_cube hb' ha
  have hK : 0 ≤ (1 + |ρ| / s) / s := by positivity
  calc _ ≤ C₀ * |h₂| := by rwa [mul_comm c₀ h₂]
    _ = 1 / s ^ 2 * (|h₁| ^ 2 * |h₂|) + (1 + |ρ| / s) / s * (|h₂| ^ 2 * |h₁|) := by
        simp only [C₀]
        rw [← sq_abs h₁]
        ring
    _ ≤ 1 / s ^ 2 * (|h₁| ^ 3 + |h₂| ^ 3) + (1 + |ρ| / s) / s * (|h₂| ^ 3 + |h₁| ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left k4 (by positivity))
          (mul_le_mul_of_nonneg_left k5 hK)
    _ = _ := by ring

end B0129
