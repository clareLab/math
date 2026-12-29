module

public import B0041.Basic.Vec
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ}

def toQ : (Fin d → ℤ) →+ (Fin d → ℚ) where
  toFun v k := v k
  map_zero' := by
    funext k
    simp
  map_add' u v := by
    funext k
    simp

@[simp] theorem toQ_apply (v : Fin d → ℤ) (k : Fin d) : toQ v k = (v k : ℚ) := rfl

theorem toQ_zsmul (m : ℤ) (v : Fin d → ℤ) : toQ (m • v) = (m : ℚ) • toQ v := by
  funext k
  simp

theorem toQ_injective : Function.Injective (toQ : (Fin d → ℤ) → Fin d → ℚ) := by
  intro u v h
  funext k
  have := congrFun h k
  simpa using this

theorem natAbs_le_of_abs_le {z : ℤ} {B : ℕ} (h : |(z : ℚ)| ≤ B) : z.natAbs ≤ B := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h1' : -(B : ℤ) ≤ z := by exact_mod_cast h1
  have h2' : z ≤ (B : ℤ) := by exact_mod_cast h2
  omega

theorem abs_le_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) : |(z : ℚ)| ≤ B := by
  have h1 : -(B : ℤ) ≤ z := by omega
  have h2 : z ≤ (B : ℤ) := by omega
  exact abs_le.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem natAbs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem abs_le_nrm (v : Fin d → ℤ) (k : Fin d) : |(v k : ℚ)| ≤ nrm v :=
  abs_le_of_natAbs_le (natAbs_le_nrm v k)

theorem abs_sign_le_one (z : ℤ) : |(Int.sign z : ℚ)| ≤ 1 := by
  rw [abs_le]
  rcases Int.sign_trichotomy z with h | h | h <;> rw [h] <;> norm_num

theorem cast_sign_mul_natAbs (z : ℤ) : (Int.sign z : ℚ) * (z.natAbs : ℚ) = z := by
  have h : ((Int.sign z * (z.natAbs : ℤ) : ℤ) : ℚ) = (z : ℚ) := by rw [Int.sign_mul_natAbs]
  rw [Int.cast_mul, Int.cast_natCast] at h
  exact h

end B0041
