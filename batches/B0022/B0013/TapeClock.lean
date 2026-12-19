module

public import B0013.BitsToTape

@[expose] public section

namespace B0013.SingleTape

open Bits Polynomial
open Machine.Stack (frame seq then_run frame_run)
open Statements (Model Halts)

def Timed (f : Word → Bool) (t : Word → Nat) :=
  ∃ m : Model, ∀ w, Halts m w (f w) (t w)

theorem weaken {m : Model} {w : Word} {b : Bool} {s t : Nat}
    (h : Halts m w b s) (le : s ≤ t) : Halts m w b t := by
  obtain ⟨k, cost, rest⟩ := h
  exact ⟨k, cost.trans le, rest⟩

theorem raw_clock {f : Word → Bool} {t : Word → Nat} (program : Bits.Runs f t) :
    ∃ P : Polynomial Nat, Timed f (fun w => P.eval (w.length + t w)) := by
  obtain ⟨p, k, run⟩ := Machine.Stack.lower program
  let full := seq frame p
  let q : Polynomial Nat := 4*X+3+C k*(2*X+1+X+1)
  refine ⟨tapeTime full q, model full, fun w => ?_⟩
  let n := w.length + t w
  have work := run w [] []
  rw [List.append_nil, List.append_nil, width_word] at work
  have ready : Machine.Stack.Runs full (w, [], [], []) ([f w], [], [], []) (q.eval n) := by
    apply (then_run (frame_run w) work).mono
    simp only [q, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, eval_C]
    exact Nat.add_le_add (by unfold n; omega) (Nat.mul_le_mul_left _ (by unfold n; omega))
  apply weaken (block_time ready).halts
  change _ ≤ (tapeTime full q).eval n
  simp only [tapeTime, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, eval_C]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right ..) _)) _)) _

end B0013.SingleTape
