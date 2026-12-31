module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Ring

public section

namespace B0198.RamifiedCharacters

theorem frobenius_parity {n : ℕ} (t : Bool) (x : InertiaProduct n) :
    (frobeniusMultiplicity t x : Binary) = (x.2.toAdd.val : Binary) := by
  cases t
  · rfl
  change ((x.2.toAdd.val % 2 : ℕ) : Binary) = _
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

theorem frobenius_square : Statements.FrobeniusSquare := by
  intro G _ n hn π t b g h
  have sq (m : ℕ) : (m : R) ^ 2 = ((m % 2 : ℕ) : R) := by
    have e : ((m % 4 : ℕ) : R) = (m : R) :=
      (ZMod.natCast_eq_natCast_iff _ _ 4).mpr (Nat.mod_mod _ _)
    rw [← e, show m % 2 = m % 4 % 2 by omega]
    generalize hm : m % 4 = k
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have eq (a d : ℕ) (e : (a : Binary) = (d : Binary)) :
      (a : R) ^ 2 = (d : R) ^ 2 ∧ 2 * (a : R) = 2 * (d : R) := by
    have hd : a % 2 = d % 2 := (ZMod.natCast_eq_natCast_iff _ _ 2).mp e
    refine ⟨by rw [sq, sq, hd], ?_⟩
    rw [show (2 : R) = ((2 : ℕ) : R) by rfl, ← Nat.cast_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff]
    change 2 * a % 4 = 2 * d % 4
    omega
  have parity (s : G) : b s ^ 2 = (frobeniusMultiplicity true (π s) : R) := by
    unfold b
    rw [(eq _ _ (frobenius_parity t (π s))).1, sq]
    rfl
  have mul : (frobeniusMultiplicity t (π (g * h)) : Binary) =
      ((frobeniusMultiplicity t (π g) + frobeniusMultiplicity t (π h) : ℕ) : Binary) := by
    rw [Nat.cast_add, frobenius_parity, frobenius_parity, frobenius_parity, map_mul,
      ← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    apply Nat.ModEq.of_dvd (dvd_pow_self 2 hn.ne')
    apply (ZMod.natCast_eq_natCast_iff _ _ (2 ^ n)).mp
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    rfl
  obtain ⟨hs, hd⟩ := eq _ _ mul
  rw [Nat.cast_add] at hs hd
  refine ⟨parity g, ?_⟩
  change b (g * h) ^ 2 = (b g + b h) ^ 2 at hs
  change 2 * b (g * h) = 2 * (b g + b h) at hd
  rw [hs, mul_sub, mul_right_comm (2 : R) (b g), hd]
  ring

end B0198.RamifiedCharacters
