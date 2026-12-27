module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0172

open Real Set

theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).hasDerivWithinAt)
      (fun y hy ↦ hf' y (interior_subset hy))
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  rwa [h0] at this

theorem hasDerivAt_pow_div (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun y ↦ y ^ (n + 1) / c) ((n + 1) * x ^ n / c) x := by
  have := (hasDerivAt_pow (n + 1) x).div_const c
  convert this using 1
  simp

theorem sin_taylor_three_le {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun y ↦ sin y - (y - y ^ 3 / 6))
    (f' := fun y ↦ cos y - (1 - y ^ 2 / 2))
    (fun y ↦ ((hasDerivAt_sin y).sub ((hasDerivAt_id' y).sub
      (hasDerivAt_pow_div 2 6 y))).congr_deriv (by push_cast; ring))
    (by simp) (fun y _ ↦ by linarith [one_sub_sq_div_two_le_cos (x := y)]) hx
  linarith

theorem cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (f' := fun y ↦ sin y - (y - y ^ 3 / 6))
    (fun y ↦ ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
      (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_cos y)).congr_deriv (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [sin_taylor_three_le hy]) hx
  linarith

theorem sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (fun y ↦ ((((hasDerivAt_id' y).sub (hasDerivAt_pow_div 2 6 y)).add
      (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_sin y)).congr_deriv (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [cos_le_taylor_four hy]) hx
  linarith

theorem cos_taylor_six_le {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y ↦ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (fun y ↦ ((hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub
      (hasDerivAt_pow_div 1 2 y)).add (hasDerivAt_pow_div 3 24 y)).sub
        (hasDerivAt_pow_div 5 720 y))).congr_deriv (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [sin_le_taylor_five hy]) hx
  linarith

theorem sin_taylor_seven_le {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y ↦ sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (f' := fun y ↦ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (fun y ↦ ((hasDerivAt_sin y).sub ((((hasDerivAt_id' y).sub
      (hasDerivAt_pow_div 2 6 y)).add (hasDerivAt_pow_div 4 120 y)).sub
        (hasDerivAt_pow_div 6 5040 y))).congr_deriv (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [cos_taylor_six_le hy]) hx
  linarith

theorem cos_le_taylor_eight {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
    (f' := fun y ↦ sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (fun y ↦ ((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
      (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y)).add
        (hasDerivAt_pow_div 7 40320 y)).sub (hasDerivAt_cos y)).congr_deriv
          (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [sin_taylor_seven_le hy]) hx
  linarith

theorem sin_le_taylor_nine {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - sin y)
    (f' := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
    (fun y ↦ ((((((hasDerivAt_id' y).sub (hasDerivAt_pow_div 2 6 y)).add
      (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_pow_div 6 5040 y)).add
        (hasDerivAt_pow_div 8 362880 y)).sub (hasDerivAt_sin y)).congr_deriv
          (by push_cast; ring))
    (by simp) (fun y hy ↦ by linarith [cos_le_taylor_eight hy]) hx
  linarith

end B0172
