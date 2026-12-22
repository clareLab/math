module

public import B0017.Statements.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0051
open B0017.Statements
open Finset

theorem logIndex_of_card {I G : Type} [AddCommGroup G] (p n k : ℕ) (hp : 1 < p)
    (H : I → AddSubgroup G) (s : Finset I) (hG : Nat.card G = p ^ n)
    (hs : Nat.card ↥(s.inf H) = p ^ (n - k)) (hk : k ≤ n) : logIndex p H s = k := by
  have lg : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  unfold logIndex
  rw [hG, hs, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hk]
  field_simp
  ring

theorem logIndex_add_of_card {I G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Finite G']
    (n : ℕ) (r : Finset I → ℕ) (H : I → AddSubgroup G) (H' : I → AddSubgroup G')
    (hr : ∀ s : Finset I, r s ≤ n) (h0 : r ∅ = 0)
    (card : ∀ s : Finset I, Nat.card ↥(s.inf H) = 2 ^ (n - r s) * Nat.card ↥(s.inf H')) :
    logIndex 2 H = fun s => (r s : ℝ) + logIndex 2 H' s := by
  have top := card ∅
  rw [inf_empty, inf_empty, AddSubgroup.card_top, AddSubgroup.card_top, h0, Nat.sub_zero] at top
  have lg : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have pos : (0 : ℝ) < Nat.card G' := by exact_mod_cast Nat.card_pos
  funext s
  have pos' : (0 : ℝ) < Nat.card ↥(s.inf H') := by exact_mod_cast Nat.card_pos
  unfold logIndex
  rw [top, card s, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) pos.ne',
    Real.log_mul (by positivity) pos'.ne', Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    Real.log_pow, Nat.cast_sub (hr s)]
  field_simp
  ring

end B0051
