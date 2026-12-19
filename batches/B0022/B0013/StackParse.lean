module

public import B0013.Reader
public import B0013.StackBuffers

@[expose] public section

namespace B0013.Machine.Stack

open Bits

variable (r : Reader)

abbrev Cursor := Option (Option r.Q)

def feed (q : Cursor r) (b : Bool) : Cursor r := q.bind fun s => s.map (fun v => r.step v b)

def success (q : Cursor r) : Bool := q.elim false Option.isNone

def check (q : Cursor r) : Word → Bool
  | [] => success r q
  | b::w => check (feed r q b) w

theorem check_spec (q : Option r.Q) (w : Word) :
    check r (some q) w = true ↔ r.accepts q w := by
  have bad (u : Word) : check r none u = false := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction w generalizing q with
  | nil => cases q <;> simp [check, success, Reader.accepts]
  | cons b w ih =>
    cases q with
    | none => exact (iff_of_false (by rw [check]; exact Bool.not_eq_true _ |>.mpr (bad w)) id)
    | some v => exact ih (r.step v b)

def read : Block where
  Label := Bool × Cursor r
  start := (false, some (some r.start))
  code
    | (false, q), h =>
      if marked h then ((pop, stay, stay, stay), some (true, q))
      else ((pop, stay, push [success r q], stay), none)
    | (true, q), h =>
      let b := marked h
      ((pop, push [b], stay, stay), some (false, feed r q b))

theorem read_path (q : Cursor r) (v w t s : Word) :
    Path (read r) (some (false, q)) (encode v ++ w, t, [], s)
      (w, v.reverse ++ t, [check r q v], s) (2 * v.length + 1) := by
  induction v generalizing q t with
  | nil => exact .step rfl .done
  | cons b v ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(v.length+1)+1 = 2*v.length+1+1+1 by omega]
    exact .step rfl (.step rfl (ih (feed r q b) (b::t)))

variable {A : Type} [Binary A]

def parse (a : A) :=
  seq (read r) (seq
    (branch (fun h => h.2.2.1.getD false)
      (seq restore (data (push [true])))
      (seq clearTemp (data (push (false :: encode a)))))
    (atom fun _ => (stay, stay, pop, stay)))

theorem parse_run (ok : r.Recognizes (encode (α := A))) (a : A) (v w s : Word) :
    Runs (parse r a) (encode v ++ w, [], [], s) (encode (unpack a v) ++ w, [], [], s)
      (4 * v.length + 5) := by
  have first := read_path r (some (some r.start)) v w [] s
  rw [List.append_nil] at first
  have accepts : check r (some (some r.start)) v = true ↔ ∃ x : A, v = encode x :=
    (check_spec r _ v).trans (ok v)
  rw [show 4 * v.length + 5 = 2 * v.length + 1 + (2 * v.length + 1 + 1 + 1 + 1) by omega]
  cases h : (decode v : Option A) with
  | some x =>
    have e := (decode_eq_some.mp h).symm
    rw [accepts.mpr ⟨x, e⟩] at first
    rw [unpack, h, enc_pair, enc_bit, ← e]
    have run := then_run (restore_run v w [true] s) (data_run (push [true]) _ _ _ _)
    refine then_run first
      (then_run (m := 1) (t := (true :: (v ++ w), [], [true], s)) ?_ (.step rfl .done))
    exact yes rfl run
  | none =>
    have bad : check r (some (some r.start)) v = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      obtain ⟨x, e⟩ := accepts.mp hx
      rw [e, decode_encode] at h
      contradiction
    rw [bad] at first
    have clean := clear_run w v.reverse [false] s
    rw [List.length_reverse] at clean
    rw [unpack, h]
    have run := then_run clean (data_run (push (false :: encode a)) _ _ _ _)
    refine then_run first (then_run (m := 1) (t := (false :: (encode a ++ w), [], [false], s)) ?_
      (.step rfl .done))
    exact no rfl run

end B0013.Machine.Stack
