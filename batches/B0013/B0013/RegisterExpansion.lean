module

public import B0013.RegisterWords

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Polynomial

def grow (q : Bool × List Word × Bool) := q.2.1.flatMap branch

theorem grow_poly : Poly grow := by
  have two : Poly branch :=
    ((Poly.const false).prepend Poly.ident).prepend
      (((Poly.const true).prepend Poly.ident).singleton)
  exact two.flatMap.comp Poly.snd.first

theorem run_level (xs : Word) (i : Nat) :
    loop grow (false, level i, xs) = level (i+xs.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, show i + (xs.length+1) = i+1+xs.length by omega, ← ih, next]
    rfl

noncomputable def workspace : Polynomial Nat := (2*X+2)*X+1

theorem buffers {s i : Nat} (le : i ≤ s) :
    width (level i) ≤ workspace.eval (2^s) := by
  rw [level_width]
  simp only [workspace, eval_add, eval_mul, eval_one, eval_X, eval_ofNat]
  have lt := le.trans (Nat.lt_two_pow_self (n := s)).le
  exact Nat.add_le_add_right
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) le)) _

noncomputable def turn (P : Polynomial Nat) :=
  1 + 2 * (workspace+2) + P.comp (workspace+2)

theorem build_bill {t : Bool × List Word × Bool → Nat} {P : Polynomial Nat}
    (fee : ∀ q, t q + width (grow q) ≤ P.eval (width q)) (s : Nat)
    (xs : Word) (i : Nat) (total : i+xs.length = s) :
    loopCost grow t false (level i) xs ≤
      1 + workspace.eval (2^s) + xs.length * (turn P).eval (2^s) := by
  induction xs generalizing i with
  | nil =>
    simp only [loopCost, List.length_nil, zero_mul, add_zero]
    exact Nat.add_le_add_left (buffers (by omega)) _
  | cons a xs ih =>
    rw [List.length_cons] at total ⊢
    rw [loopCost, Nat.succ_mul xs.length]
    have first : width (false, level i, a) ≤ workspace.eval (2^s)+2 := by
      simp only [width_pair, width_bit]
      have := buffers (show i ≤ s by omega)
      omega
    have bill : t (false, level i, a) ≤ P.eval (workspace.eval (2^s)+2) :=
      (Nat.le_add_right ..).trans ((fee _).trans (Bits.eval_mono _ first))
    have tail := ih (i+1) (by omega)
    rw [next] at tail
    change 1 + 2 * width (false, level i, a) + t (false, level i, a) +
      loopCost grow t false ((level i).flatMap branch) xs ≤ _
    have eq : (turn P).eval (2^s) =
        1 + 2*(workspace.eval (2^s)+2) + P.eval (workspace.eval (2^s)+2) := by
      simp [turn]
    have now : 1+2*width (false, level i, a)+t (false, level i, a) ≤ (turn P).eval (2^s) :=
      by rw [eq]; omega
    omega

theorem expand :
    ∃ t, ∃ P : Polynomial Nat, Runs (fun w : Word => level w.length) t ∧
      ∀ w, t w + width (level w.length) ≤ P.eval (2^w.length) := by
  have initial : Poly (fun w : Word => (false, level 0, w)) :=
    (Poly.const false).pair ((Poly.const _).pair Poly.ident)
  obtain ⟨i, Q, setup, start⟩ := initial.on_words
  obtain ⟨t, P, body, fee⟩ := grow_poly
  have work := setup.comp (Runs.iter body)
  have eq : (fun w : Word => loop grow (false, level 0, w)) = (fun w => level w.length) := by
    funext w
    rw [run_level, zero_add]
  rw [eq] at work
  refine ⟨_, Q + (1 + workspace + X * turn P) + workspace, work, fun w => ?_⟩
  have cap := (start w).trans (Bits.eval_mono Q (Nat.lt_two_pow_self (n := w.length)).le)
  have last := buffers (le_refl w.length)
  have cost := build_bill fee w.length w 0 (by omega)
  have lift := Nat.mul_le_mul_right ((turn P).eval (2^w.length))
    (Nat.lt_two_pow_self (n := w.length)).le
  simp only [eval_add, eval_one, eval_mul, eval_X]
  exact Nat.add_le_add (Nat.add_le_add cap (cost.trans (Nat.add_le_add_left lift _))) last

end B0013.Register
