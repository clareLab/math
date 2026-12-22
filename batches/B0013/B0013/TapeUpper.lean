module

public import B0013.TapeClock
public import B0013.RegisterUpper

@[expose] public section

namespace B0013.SingleTape
open Statements SingleTape Polynomial

theorem upper (d : Nat) (wide : 3 ≤ d) :
    ∃ (m : Model) (c : Nat) (P : Polynomial Nat),
      (∀ w, Register.solve d w = true ↔ Raw.Language d w) ∧
      ∀ w : Word, Halts m w (Register.solve d w)
        (2^(c*(Raw.existCount (Register.load w).2+1)^exponent d)*P.eval w.length) := by
  obtain ⟨t, c, P, program, correct, htime⟩ := Register.upper d wide
  obtain ⟨q, m, run⟩ := raw_clock program
  obtain ⟨a, stretch⟩ := Register.scale_poly q
  refine ⟨m, a*c, q.comp (X+P), correct, fun w => weaken (run w) ?_⟩
  let k := Raw.existCount (Register.load w).2
  let b := 2^(c*(k+1)^exponent d)
  have pb : 0 < b := Nat.pow_pos (by decide)
  have size : w.length + t w ≤ b*((X+P).eval w.length) := by
    rw [eval_add, eval_X, mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ pb) (htime w)
  refine (Bits.eval_mono q size).trans ((stretch _ _ pb).trans_eq ?_)
  rw [eval_comp, mul_assoc, mul_comm a, pow_mul]

end B0013.SingleTape
