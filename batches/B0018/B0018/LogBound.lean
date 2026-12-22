module

public import B0018.WindowBound
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat Statements
private theorem window_card_le (n : ℕ) : (roughComposites n (n / 2)).card ≤ 2*n := by
  refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
  rw [window, Nat.card_Ioo, show (n+1)^2 = n^2+2*n+1 by ring]
  omega

theorem rough_composite_log_bound (n : ℕ) :
    (Nat.log 2 n)^2*(roughComposites n (n / 2)).card ≤ 3276*80^2*n := by
  by_cases small : Nat.log 2 n ≤ 3000
  · calc
      _ ≤ 3000^2*(2*n) := Nat.mul_le_mul (Nat.pow_le_pow_left small _) (window_card_le n)
      _ = (3000^2*2)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (show 3000^2*2 ≤ 3276*80^2 by decide)
  have pn : n ≠ 0 := by intro e; simp [e] at small
  let h := (Nat.log 2 n-10)/72
  have hsize : 2^(10*1+72*h) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (show 10*1+72*h ≤ Nat.log 2 n by unfold h; omega)).trans
      (Nat.pow_log_le_self _ pn)
  have size : Nat.log 2 n ≤ 80*h := by unfold h; omega
  have key : h^2*(roughComposites n (n / 2)).card ≤ 3276*1*n := by
    simpa only [pow_one] using rough_composite_bound hsize
  calc
    _ ≤ (80*h)^2*(roughComposites n (n / 2)).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)
    _ = 80^2*(h^2*(roughComposites n (n / 2)).card) := by ring
    _ ≤ 80^2*(3276*1*n) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

end B0018
