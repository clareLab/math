module

public import B0018.DirichletApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {n C Q a b r s x y : ℕ}

structure BandPoint (n C r s : ℕ) : Prop where
  low : n < C*r
  high : C*r ≤ 2*n
  left : r ≤ n
  right : n < s
  lower : n^2 < r*s
  upper : r*s ≤ n^2+2*n

theorem BandPoint.rpos (h : BandPoint n C r s) : 0 < r := by
  by_contra! no
  have := h.low
  simp [Nat.eq_zero_of_le_zero no] at this

theorem BandPoint.cpos (h : BandPoint n C r s) : 0 < C := by
  by_contra! no
  have := h.low
  simp [Nat.eq_zero_of_le_zero no] at this

theorem BandPoint.height (h : BandPoint n C r s) : s ≤ 3*C*n := by
  have pos := h.rpos.trans_le h.left
  have up : r*s ≤ 3*n*n := by nlinarith [h.upper]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ C*r*s := Nat.mul_le_mul_right _ h.low.le
    _ = C*(r*s) := mul_assoc ..
    _ ≤ C*(3*n*n) := Nat.mul_le_mul_left _ up
    _ = _ := by ring

theorem BandPoint.scale (h : BandPoint n C r s) (hsize : C^2*Q^4 ≤ n) : C*Q^4 ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ h.cpos
  rw [← mul_assoc, ← sq]
  exact hsize.trans h.low.le

private theorem product_gap (h : BandPoint n C r s) (g : BandPoint n C x y) :
    |(x:ℤ)*y - (r:ℤ)*s| ≤ 2*(n:ℤ) := by
  have lo : (n:ℤ)^2 < (r:ℤ)*s := by exact_mod_cast h.lower
  have up : (r:ℤ)*s ≤ (n:ℤ)^2 + 2*n := by exact_mod_cast h.upper
  have lo' : (n:ℤ)^2 < (x:ℤ)*y := by exact_mod_cast g.lower
  have up' : (x:ℤ)*y ≤ (n:ℤ)^2 + 2*n := by exact_mod_cast g.upper
  rw [abs_le]
  constructor <;> linarith

private theorem curvature {W : ℕ} (h : BandPoint n C r s) (g : BandPoint n C x y)
    (hsize : C*W^2 ≤ x) (small : |(x:ℤ)-r| ≤ W) (gap : |(x:ℤ)*y-r*s| ≤ 2*n) :
    |((x:ℤ)-r)*(y-s)| ≤ 5*(n:ℤ) := by
  have cx : (C:ℤ)*W^2 ≤ x := by exact_mod_cast hsize
  have height : (s:ℤ) ≤ 3*C*(n:ℤ) := by exact_mod_cast h.height
  have wx : (W:ℤ) ≤ x := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) W).trans
      ((Nat.le_mul_of_pos_left _ h.cpos).trans hsize)
  have pos : (0:ℤ) < x := by exact_mod_cast g.rpos
  have major : |(x:ℤ)*((y:ℤ)-s)| ≤ |(x:ℤ)*y-r*s| + (s:ℤ)*W := by
    rw [show (x:ℤ)*(y-s) = (x*y-r*s)-s*(x-r) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, Int.abs_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by positivity))
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = |(x:ℤ)-r| * |(x:ℤ)*((y:ℤ)-s)| := by
      rw [abs_mul, abs_mul, Int.abs_natCast]; ring
    _ ≤ W*(|(x:ℤ)*y-r*s|+(s:ℤ)*W) := mul_le_mul small major (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left cx (Int.natCast_nonneg n),
        mul_le_mul_of_nonneg_left wx (Int.natCast_nonneg n),
        mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg W),
        mul_le_mul_of_nonneg_left height (show (0:ℤ) ≤ (W:ℤ)^2 by positivity)]

theorem straighten (h : BandPoint n C r s) (g : BandPoint n C x y)
    (hsize : C^2*Q^4 ≤ n) (den : b ≤ Q) (close : DirichletApprox Q r s a b)
    (start : r ≤ x) (stop : x < r+b*Q) :
    |((a:ℤ)*x+b*y) - ((a:ℤ)*r+b*s)| ≤ 8*(C:ℤ)*b := by
  have gap := product_gap h g
  have d : |(x:ℤ)-r| ≤ (b:ℤ)*Q := by
    rw [abs_of_nonneg (by omega)]
    have hi : (x:ℤ) < r+(b:ℤ)*Q := by exact_mod_cast stop
    omega
  have space : C*(Q*Q)^2 ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ g.cpos
    rw [show C*(C*(Q*Q)^2) = C^2*Q^4 by ring]
    exact hsize.trans g.low.le
  have cv := curvature h g space (d.trans (by exact_mod_cast Nat.mul_le_mul_right Q den)) gap
  have err : |approxError a b r s * ((x:ℤ)-r)| ≤ (b:ℤ)*r := by
    rw [abs_mul]
    have e := mul_le_mul_of_nonneg_left d (abs_nonneg (approxError a b r s))
    unfold DirichletApprox at close
    linarith only [e, mul_le_mul_of_nonneg_left close (Int.natCast_nonneg b)]
  have br : (b:ℤ)*r ≤ (b:ℤ)*(C*r : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left b (h.left.trans h.low.le)
  have bn : (b:ℤ)*n ≤ (b:ℤ)*(C*r : ℤ) := by exact_mod_cast Nat.mul_le_mul_left b h.low.le
  have pos : (0:ℤ) < r := by exact_mod_cast h.rpos
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos, ← abs_mul]
  simp only [abs_of_pos pos]
  rw [show (r:ℤ)*(a*x+b*y-(a*r+b*s) : ℤ) =
      approxError a b r s*(x-r) + b*(x*y-r*s) - b*((x-r)*(y-s)) by unfold approxError; ring]
  refine ((abs_sub _ _).trans (add_le_add_left (abs_add_le ..) _)).trans ?_
  rw [abs_mul (b:ℤ), abs_mul (b:ℤ), Int.abs_natCast]
  linarith only [err, br, bn, mul_le_mul_of_nonneg_left cv (Int.natCast_nonneg b),
    mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg b)]

end B0018
