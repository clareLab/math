module

public import B0018.ProductSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {f : LatticeMap} {W H h D : ℕ}

private theorem error_le (dw : D^8 ≤ W) (dh : D^8 ≤ H) :
    ((W:ℚ)+H+(D:ℚ)^4)*D^8 ≤ 3*(W:ℚ)*H := by
  have a : (D:ℚ)^8 ≤ W := by exact_mod_cast dw
  have b : (D:ℚ)^8 ≤ H := by exact_mod_cast dh
  have c : (D:ℚ)^4 ≤ W := by
    by_cases zero : D = 0
    · simp [zero]
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 4 ≤ 8)).trans dw
  have a' := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℚ) H)
  have b' := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) W)
  have c' := mul_le_mul_of_nonneg_right c (show (0:ℚ) ≤ D^8 by positivity)
  linarith

theorem residueInjective_sieve_bound (hf : ResidueInjective f) (dw : (2^h)^8 ≤ W) (dh : (2^h)^8 ≤ H)
    {S : Finset Pair} (hS : ∀ z ∈ S, RoughPair (2^h) z)
    (cover : ∀ z ∈ S, ∃ p ∈ box W H, f p = ((z.1:ℤ), (z.2:ℤ))) :
    h^2*S.card ≤ 64*W*H := by
  let D := 2^h
  have pos : 1 ≤ D := Nat.pow_pos (by decide)
  have one := one_le_squarefreeHarmonic pos
  have oneSq : 1 ≤ (squarefreeHarmonic D)^2 := one_le_pow₀ one
  have area : (0:ℚ) ≤ W*H := by positivity
  have le : (S.card:ℚ)*squarefreeHarmonic D^4 ≤ (W:ℚ)*H*(squarefreeHarmonic D)^2 + 3*W*H :=
    (card_mul_squarefreeHarmonic_le pos hS cover).trans ((weightedCount_le hf D W H).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mean_bounds D).1 (mean_bounds D).2 2) area) (error_le dw dh)))
  have reduced : (S.card:ℚ)*squarefreeHarmonic D^2 ≤ 4*W*H := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < squarefreeHarmonic D^2 by linarith)
    have h := mul_le_mul_of_nonneg_left oneSq area
    linarith only [h, le]
  have low : (h:ℚ) ≤ 4*squarefreeHarmonic D := by
    change (h:ℚ) ≤ 4*squarefreeHarmonic (2^h)
    linarith [le_squarefreeHarmonic_two_pow h]
  have scale := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2)
    (Nat.cast_nonneg (α := ℚ) S.card)
  have done : (h:ℚ)^2*S.card ≤ 64*W*H := by linarith only [scale, reduced]
  exact_mod_cast done

end B0018
