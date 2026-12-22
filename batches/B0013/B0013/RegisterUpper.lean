module

public import B0013.RegisterRun
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Polynomial

theorem scale_poly (P : Polynomial Nat) :
    ∃ a : Nat, ∀ b x : Nat, 0 < b → P.eval (b*x) ≤ b^a * P.eval x := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    refine ⟨n, fun b x _ => ?_⟩
    rw [eval_monomial, eval_monomial, mul_pow]
    exact le_of_eq (by ac_rfl)
  | add P Q hp hq =>
    obtain ⟨i, p⟩ := hp
    obtain ⟨j, q⟩ := hq
    refine ⟨i+j, fun b x pos => ?_⟩
    rw [eval_add, eval_add, mul_add]
    exact Nat.add_le_add
      ((p b x pos).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))))
      ((q b x pos).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))))

theorem two_pow_size_le (n : Nat) : 2^n.size ≤ 2*(n+1) := by
  cases h : n.size with
  | zero => simp; omega
  | succ a =>
    have le : 2^a ≤ n := Nat.lt_size.mp (by omega)
    rw [pow_succ]
    omega

noncomputable def sizePoly : Polynomial Nat := X + 8*(X+3)^2

private theorem scale_word (w : Word) (d : Nat) :
    w.length + 2^depth d (load w).2 ≤
      2^universalRadius d (Raw.existCount (load w).2) * sizePoly.eval w.length := by
  let p := (load w).2
  have small : p.1.length ≤ w.length+2 := by
    have le : width p ≤ w.length+2 := load_width w
    rw [Raw.bit_length] at le
    omega
  have size : 2^width p.1.length ≤ 8*(w.length+3)^2 := by
    rw [width_nat, pow_succ, mul_comm 2 (Nat.size _), pow_mul]
    have cap : 2^p.1.length.size ≤ 2*(w.length+3) :=
      (two_pow_size_le _).trans (by omega)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap 2)).trans_eq (by ring)
  simp only [depth, pow_add, sizePoly, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
  rw [mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ size)

theorem upper (d : Nat) (wide : 3 ≤ d) :
    ∃ t, ∃ C : Nat, ∃ P : Polynomial Nat,
      Runs (solve d) t ∧ (∀ w, solve d w = true ↔ Raw.Language d w) ∧
      ∀ w, t w ≤ 2^(C * (Raw.existCount (load w).2 + 1)^exponent d) * P.eval w.length := by
  obtain ⟨t, P, program, htime⟩ := run d
  obtain ⟨a, stretch⟩ := scale_poly P
  refine ⟨t, a*(coefficient d+d+1), P.comp sizePoly, program, solve_iff wide, fun w => ?_⟩
  apply (htime w).trans
  apply (Bits.eval_mono _ (scale_word w d)).trans
  rw [eval_comp, mul_assoc, mul_comm a, pow_mul]
  exact stretch _ _ (Nat.pow_pos (by decide))

end B0013.Register
