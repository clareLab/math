module

public import B0013.TapeSweep

@[expose] public section

namespace B0013.SingleTape

open Bits Turing Polynomial
open Machine.Stack (Block frame unframe seq then_run frame_run unframe_run)
open Statements (Model Halts)

def Emits (m : Model) (x y : Word) (bound : Nat) : Prop :=
  ∃ k ≤ bound, ∃ d : TM0.Cfg m.Γ m.Λ,
    (flip bind (TM0.step m.table))^[k] (some (TM0.init (x.map m.input))) = some d ∧
    TM0.step m.table d = none ∧ d.Tape = Tape.mk₁ (y.map m.input) ∧ m.answer d.q = y.headD false

theorem Emits.halts {m : Model} {x : Word} {b : Bool} {n : Nat}
    (h : Emits m x [b] n) : Halts m x b n := by
  obtain ⟨k, le, d, run, stop, _, out⟩ := h
  exact ⟨k, le, d, run, stop, out⟩

theorem block_time {p : Block} {x y : Word} {n : Nat}
    (h : Machine.Stack.Runs p (x, [], [], []) (y, [], [], []) n) :
    Emits (model p) x y (n * (3 * (x.length + n * delay p) + 4) + 1) := by
  obtain ⟨k, bound, run⟩ := path_time p h
  rw [cols_input, cols_input] at run
  let t := Tape.mk₁ (y.map letter)
  have he : (t.head.1.getD false) = y.headD false := by cases y <;> rfl
  have final : Walk p (.main none) t (.halt (y.headD false)) t 1 := by
    have e : code p (.main none) t.head = some (.halt (y.headD false), .write t.head) := by
      rw [code, he]
    simpa only [Tape.write_self] using write (t := t) e
  have last := run.then final
  refine ⟨1+k, ?_, ⟨Label.halt (y.headD false), t⟩, last, rfl, rfl, rfl⟩
  simp only [height, List.length_nil, Nat.max_zero] at bound
  omega

noncomputable def tapeTime (p : Block) (q : Polynomial Nat) :=
  q * (3 * (X + q * C (delay p)) + 4) + 1

def Transducer (f : Word → Word) : Prop :=
  ∃ (m : Model) (p : Polynomial Nat), ∀ x, Emits m x (f x) (p.eval x.length)

theorem transducer {f : Word → Word} (h : Poly f) : Transducer f := by
  obtain ⟨p, q, run⟩ := Machine.poly_block h
  obtain ⟨t, b, _, bound⟩ := h
  let size : Polynomial Nat := 2 * X + 1
  let post := 4 * (b.comp size) + 3
  let cost := 4 * X + 3 + q.comp size + post
  let full := seq (seq frame p) unframe
  refine ⟨model full, tapeTime full cost, fun x => ?_⟩
  have r : Machine.Stack.Runs full (x, [], [], []) (f x, [], [], []) (cost.eval x.length) := by
    apply (then_run (then_run (frame_run x) (run x)) (unframe_run (f x))).mono
    have hb := bound x
    have eq : (encode x).length = 2 * x.length + 1 := width_word x
    rw [width_word x] at hb
    change t x + (encode (f x)).length ≤ _ at hb
    simp only [cost, post, size, eval_add, eval_mul, eval_ofNat, eval_X, eval_comp, eval_one, eq]
    omega
  simp only [tapeTime, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, eval_C]
  exact block_time r

end B0013.SingleTape
