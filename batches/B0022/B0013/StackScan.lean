module

public import B0013.StackCode

@[expose] public section

namespace B0013.Machine.Stack

open Bits
open Statements (frame)

inductive Target | discard | temp | other

def toTemp (d : Target) (x t : Word) : Word :=
  match d with
  | .temp => x.reverse ++ t
  | _ => t

def toOther (d : Target) (x u : Word) : Word :=
  match d with
  | .other => x.reverse ++ u
  | _ => u

@[simp] theorem toTemp_append (d : Target) (x y t : Word) :
    toTemp d (x ++ y) t = toTemp d y (toTemp d x t) := by
  cases d <;> simp [toTemp]

@[simp] theorem toOther_append (d : Target) (x y u : Word) :
    toOther d (x ++ y) u = toOther d y (toOther d x u) := by
  cases d <;> simp [toOther]

def pass (d : Target) : Block :=
  atom fun h =>
    let b := h.1.getD false
    match d with
    | .discard => (pop, stay, stay, stay)
    | .temp => (pop, push [b], stay, stay)
    | .other => (pop, stay, push [b], stay)

def Moves (p : Block) (d : Target) (x : Word) : Prop :=
  ∀ w t u s : Word, Runs p (x ++ w, t, u, s) (w, toTemp d x t, toOther d x u, s) (2 * x.length)

theorem pass_run (d : Target) (b : Bool) : Moves (pass d) d [b] := by
  intro w t u s
  cases d <;> exact .step rfl .done

theorem Moves.join {p q : Block} {d : Target} {x y : Word} (h : Moves p d x)
    (k : Moves q d y) : Moves (seq p q) d (x ++ y) := by
  intro w t u s
  rw [List.append_assoc, toTemp_append, toOther_append, List.length_append, Nat.mul_add]
  exact then_run (h ..) (k ..)

def marked (h : Tops) := h.1.getD false

def series (d : Target) (item : Block) :=
  seq (repeatWhile marked (seq (pass d) item)) (pass d)

theorem series_run {d : Target} {item : Block} {A : Type} {put : A → Word}
    (h : ∀ a, Moves item d (put a)) (xs : List A) : Moves (series d item) d (frame put xs) := by
  have aux (ys : List A) (w t u s : Word) :
      ∃ (v r : Word) (n : Nat), n + 1 = 2 * (frame put ys).length ∧
        Runs (repeatWhile marked (seq (pass d) item)) (frame put ys ++ w, t, u, s)
          (false::w, v, r, s) n ∧
        Runs (pass d) (false::w, v, r, s)
          (w, toTemp d (frame put ys) t, toOther d (frame put ys) u, s) 1 := by
    induction ys generalizing t u with
    | nil =>
      refine ⟨t, u, 1, rfl, stop rfl, ?_⟩
      cases d <;> exact .step rfl .done
    | cons a ys ih =>
      let l := [true] ++ put a
      obtain ⟨v, r, n, hn, loop, final⟩ := ih (toTemp d l t) (toOther d l u)
      have e : frame put (a :: ys) = l ++ frame put ys := by simp [l, frame]
      rw [e, List.length_append, List.append_assoc, toTemp_append, toOther_append]
      refine ⟨v, r, 1 + 2 * (put a).length + n + 1, ?_, ?_, final⟩
      · simp [l]; omega
      · have first : Runs (seq (pass d) item) (l ++ (frame put ys ++ w), t, u, s)
            (frame put ys ++ w, toTemp d l t, toOther d l u, s) (1 + 2 * (put a).length) := by
          unfold l
          rw [List.append_assoc, toTemp_append, toOther_append]
          apply then_run _ (h a ..)
          cases d <;> exact .step rfl .done
        exact again rfl first loop
  intro w t u s
  obtain ⟨_, _, _, hn, run, final⟩ := aux xs w t u s
  rw [← hn]
  exact then_run run final

def scan {A : Type} (d : Target) : Format A → Block
  | .bit => pass d
  | .nat => series d (pass d)
  | .pair a b => seq (scan d a) (scan d b)
  | .seq a => series d (scan d a)

theorem scan_run {A : Type} (d : Target) (f : Format A) (x : A) :
    Moves (scan d f) d (f.put x) := by
  induction f with
  | bit => exact pass_run d x
  | nat => exact series_run (pass_run d) (Computability.encodeNat x)
  | pair a b ha hb => exact (ha _).join (hb _)
  | seq a ha => exact series_run ha x

def transfer (d : Target) (A : Type) [Binary A] := scan d (Binary.format (α := A))

variable {A : Type} [Binary A] (x : A) (w t u s : Word)

theorem move : Runs (transfer .temp A) (encode x ++ w, t, u, s)
    (w, (encode x).reverse ++ t, u, s) (2 * width x) :=
  scan_run .temp Binary.format x w t u s

theorem moveOther : Runs (transfer .other A) (encode x ++ w, t, u, s)
    (w, t, (encode x).reverse ++ u, s) (2 * width x) :=
  scan_run .other Binary.format x w t u s

theorem erase : Runs (transfer .discard A) (encode x ++ w, t, u, s)
    (w, t, u, s) (2 * width x) :=
  scan_run .discard Binary.format x w t u s

end B0013.Machine.Stack
