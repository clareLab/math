module

public import B0142.Detection.Root
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace B0142

open Real Set

theorem hasDerivAt_log_sinh {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ log (sinh y)) (cosh y / sinh y) y :=
  (hasDerivAt_sinh y).log (sinh_pos_iff.2 hy).ne'

theorem hasDerivAt_coth {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ cosh y / sinh y) (-1 / sinh y ^ 2) y := by
  have h := (hasDerivAt_cosh y).div (hasDerivAt_sinh y) (sinh_pos_iff.2 hy).ne'
  convert h using 2
  linear_combination cosh_sq y

theorem strictMonoOn_neg_inv_sinh_sq : StrictMonoOn (fun y ↦ -1 / sinh y ^ 2) (Ioi 0) := by
  intro x hx y hy hxy
  have hsx : 0 < sinh x := sinh_pos_iff.2 hx
  have hlt : sinh x < sinh y := sinh_lt_sinh.2 hxy
  have h2 : sinh x ^ 2 < sinh y ^ 2 := pow_lt_pow_left₀ hlt hsx.le two_ne_zero
  simp only [neg_div]
  exact neg_lt_neg (one_div_lt_one_div_of_lt (pow_pos hsx 2) h2)

theorem strictConvexOn_coth : StrictConvexOn ℝ (Ioi 0) (fun y ↦ cosh y / sinh y) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_coth hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  exact strictMonoOn_neg_inv_sinh_sq.congr fun y hy ↦ (hasDerivAt_coth hy).deriv.symm

theorem hasDerivAt_sq_mul_log_sinh {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y ^ 2 * log (sinh y))
      (2 * y * log (sinh y) + y ^ 2 * (cosh y / sinh y)) y := by
  have h := (hasDerivAt_pow 2 y).mul (hasDerivAt_log_sinh hy)
  convert h using 1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]

theorem hasDerivAt_deriv_sq_mul_log_sinh {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ 2 * y * log (sinh y) + y ^ 2 * (cosh y / sinh y))
      (2 * log (sinh y) + 4 * y * (cosh y / sinh y) - y ^ 2 / sinh y ^ 2) y := by
  have h := (((hasDerivAt_id' y).const_mul 2).mul (hasDerivAt_log_sinh hy)).add
    ((hasDerivAt_pow 2 y).mul (hasDerivAt_coth hy))
  convert h using 1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

theorem strictMonoOn_second_deriv_sq_mul_log_sinh : StrictMonoOn
    (fun y ↦ 2 * log (sinh y) + 4 * y * (cosh y / sinh y) - y ^ 2 / sinh y ^ 2) (Ioi 0) := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt
      (fun y ↦ 2 * log (sinh y) + 4 * y * (cosh y / sinh y) - y ^ 2 / sinh y ^ 2)
      ((6 * cosh y * sinh y ^ 2 - 6 * y * sinh y + 2 * y ^ 2 * cosh y) / sinh y ^ 3) y := by
    intro y hy
    have hs : 0 < sinh y := sinh_pos_iff.2 hy
    have h := (((hasDerivAt_log_sinh hy).const_mul 2).add
      (((hasDerivAt_id' y).const_mul 4).mul (hasDerivAt_coth hy))).sub
      ((hasDerivAt_pow 2 y).div ((hasDerivAt_sinh y).pow 2) (pow_pos hs 2).ne')
    convert h using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hd y hy).deriv]
  have hs : 0 < sinh y := sinh_pos_iff.2 hy
  have hc : 1 ≤ cosh y := one_le_cosh y
  have hys : y < sinh y := self_lt_sinh_iff.2 hy
  have hsc : 0 < sinh y * (sinh y * cosh y - y) := mul_pos hs (by nlinarith)
  apply div_pos _ (pow_pos hs 3)
  nlinarith [mul_pos (pow_pos hy 2) (zero_lt_one.trans_le hc)]

theorem strictConvexOn_deriv_sq_mul_log_sinh : StrictConvexOn ℝ (Ioi 0)
    (fun y ↦ 2 * y * log (sinh y) + y ^ 2 * (cosh y / sinh y)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_deriv_sq_mul_log_sinh hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  exact strictMonoOn_second_deriv_sq_mul_log_sinh.congr fun y hy ↦
    (hasDerivAt_deriv_sq_mul_log_sinh hy).deriv.symm

theorem hasDerivAt_mul_coth {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y * cosh y / sinh y) ((sinh y * cosh y - y) / sinh y ^ 2) y := by
  have h := ((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).div (hasDerivAt_sinh y)
    (sinh_pos_iff.2 hy).ne'
  convert h using 2
  simp only [Pi.mul_apply]
  linear_combination y * cosh_sq y

theorem strictMonoOn_mul_coth : StrictMonoOn (fun y ↦ y * cosh y / sinh y) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_mul_coth hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_mul_coth hy).deriv]
  have hs : 0 < sinh y := sinh_pos_iff.2 hy
  have hys : y < sinh y := self_lt_sinh_iff.2 hy
  have hc : 1 ≤ cosh y := one_le_cosh y
  exact div_pos (by nlinarith) (pow_pos hs 2)

theorem strictMonoOn_deriv_mul_coth :
    StrictMonoOn (fun y ↦ (sinh y * cosh y - y) / sinh y ^ 2) (Ioi 0) := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ (sinh y * cosh y - y) / sinh y ^ 2)
      (2 * (y * cosh y - sinh y) / sinh y ^ 3) y := by
    intro y hy
    have hs : 0 < sinh y := sinh_pos_iff.2 hy
    have h := (((hasDerivAt_sinh y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_id' y)).div
      ((hasDerivAt_sinh y).pow 2) (pow_pos hs 2).ne'
    convert h using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    rw [div_eq_div_iff (pow_pos hs 3).ne' (pow_pos (pow_pos hs 2) 2).ne']
    linear_combination (sinh y ^ 5) * cosh_sq y
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hd y hy).deriv]
  have hs : 0 < sinh y := sinh_pos_iff.2 hy
  have hk := sinh_lt_mul_cosh hy
  exact div_pos (by linarith) (pow_pos hs 3)

theorem convexOn_mul_coth : ConvexOn ℝ (Ioi 0) (fun y ↦ y * cosh y / sinh y) := by
  refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_mul_coth hy).continuousAt.continuousWithinAt) ?_).convexOn
  rw [interior_Ioi]
  exact strictMonoOn_deriv_mul_coth.congr fun y hy ↦ (hasDerivAt_mul_coth hy).deriv.symm

end B0142
