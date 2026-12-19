module

public import B0013.StackScan

@[expose] public section

namespace B0013.Machine.Stack

open Bits

def data (e : Edit) := atom fun _ => (e, stay, stay, stay)

theorem data_run (e : Edit) (w t u s : Word) :
    Runs (data e) (w, t, u, s) (edit e w, t, u, s) 1 := .step rfl .done

def back (f g : Bool → Word) : Block :=
  repeatWhile (fun h => h.2.1.isSome) (atom fun h =>
    let b := h.2.1.getD false
    (push (f b), pop, stay, push (g b)))

theorem back_run (f g : Bool → Word) (w t u s : Word) :
    Runs (back f g) (w, t, u, s)
      (t.reverse.flatMap f ++ w, [], u, t.reverse.flatMap g ++ s) (2 * t.length + 1) := by
  induction t generalizing w s with
  | nil => exact stop rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, List.append_assoc, List.append_assoc, List.length_cons]
    have h := ih (f b ++ w) (g b ++ s)
    rw [show 2 * (t.length + 1) + 1 = 1 + (2 * t.length + 1) + 1 by omega]
    exact again rfl (.step rfl .done) h

def restore := back (fun b => [b]) (fun _ => [])
def clearTemp := back (fun _ => []) (fun _ => [])
def frameBit (b : Bool) : Word := [true, b]

theorem framed_bits (w : Word) : w.flatMap frameBit ++ [false] = encode w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frameBit, Bits.enc_cons, Bits.enc_bit, ← ih]

theorem flat_nil (xs : Word) : xs.flatMap (fun _ => ([] : Word)) = [] := by
  induction xs <;> simp [*]

theorem restore_run (x w u s : Word) :
    Runs restore (w, x.reverse, u, s) (x ++ w, [], u, s) (2 * x.length + 1) := by
  simpa [restore, flat_nil] using back_run (fun b => [b]) (fun _ => []) w x.reverse u s

theorem clear_run (w t u s : Word) :
    Runs clearTemp (w, t, u, s) (w, [], u, s) (2 * t.length + 1) := by
  simpa [clearTemp, flat_nil] using back_run (fun _ => []) (fun _ => []) w t u s

def duplicate (A : Type) [Binary A] :=
  seq (transfer .temp A) (seq (atom fun _ => (stay, stay, stay, push [false]))
    (back (fun b => [b]) frameBit))

theorem duplicate_run {A : Type} [Binary A] (x : A) (w s : Word) :
    Runs (duplicate A) (encode x ++ w, [], [], s)
      (encode x ++ w, [], [], encode (encode x) ++ s) (4 * width x + 2) := by
  have b := back_run (fun b => [b]) frameBit w (encode x).reverse [] (false::s)
  simp at b
  rw [← framed_bits, List.append_assoc]
  have first := move x w [] [] s
  rw [List.append_nil] at first
  rw [show 4 * width x + 2 = 2 * width x + (1 + (2 * width x + 1)) by omega]
  exact then_run first (then_run (.step rfl .done) b)

def unpackSave (keep : Bool) :=
  seq (repeatWhile (fun h => h.2.2.2.getD false)
    (seq (atom fun _ => (stay, stay, stay, pop))
      (atom fun h => (stay, if keep then push [h.2.2.2.getD false] else stay, stay, pop))))
    (atom fun _ => (stay, stay, stay, pop))

theorem unpack_run (keep : Bool) (x w t u s : Word) :
    Runs (unpackSave keep) (w, t, u, encode x ++ s)
      (w, if keep then x.reverse ++ t else t, u, s) (3*x.length+1+1) := by
  unfold unpackSave
  refine then_run (t := (w, if keep then x.reverse ++ t else t, u, false::s)) ?_ (.step rfl .done)
  induction x generalizing t with
  | nil => cases keep <;> exact stop rfl
  | cons b x ih =>
    rw [List.length_cons, show 3 * (x.length + 1) + 1 = (1+1) + (3*x.length+1) + 1 by omega]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    cases keep
    · exact again rfl (then_run (.step rfl .done) (.step rfl .done)) (ih t)
    · exact again rfl (then_run (.step rfl .done) (.step rfl .done)) (ih (b::t))

def recover := seq (unpackSave true) restore

theorem recover_run (x w s : Word) :
    Runs recover (w, [], [], encode x ++ s) (x ++ w, [], [], s) (5 * x.length + 3) := by
  have a := unpack_run true x w [] [] s
  simp only [ite_true, List.append_nil] at a
  rw [show 5 * x.length + 3 = 3*x.length+1+1 + (2*x.length+1) by omega]
  exact then_run a (restore_run ..)

def clearOther := repeatWhile (fun h => h.2.2.1.isSome) (atom fun _ => (stay, stay, pop, stay))

theorem other_run (w u s : Word) :
    Runs clearOther (w, [], u, s) (w, [], [], s) (2*u.length+1) := by
  induction u with
  | nil => exact stop rfl
  | cons b u ih =>
    rw [List.length_cons, show 2*(u.length+1)+1 = 1+(2*u.length+1)+1 by omega]
    exact again rfl (.step rfl .done) ih

def matchTops (h : Tops) := h.2.1.isSome && (h.2.1 == h.2.2.1)
def matchLoop := repeatWhile matchTops (atom fun _ => (stay, pop, pop, stay))
def finishMatch := seq (atom fun h =>
  (push [h.2.1.isNone && h.2.2.1.isNone], stay, stay, stay)) (seq clearTemp clearOther)
def compareWords := seq matchLoop finishMatch

theorem compare_run (x y w s : Word) :
    Runs compareWords (w, x, y, s) (decide (x = y)::w, [], [], s) (2*(x.length+y.length)+4) := by
  have aux (a b : Word) : ∃ t u : Word, ∃ n,
      Runs matchLoop (w, a, b, s) (w, t, u, s) n ∧
      (t.isEmpty && u.isEmpty) = decide (a = b) ∧
      n + 2*(t.length+u.length) ≤ 2*(a.length+b.length)+1 := by
    induction a generalizing b with
    | nil =>
      refine ⟨[], b, 1, stop rfl, ?_, by omega⟩
      cases b <;> rfl
    | cons h a ih =>
      cases b with
      | nil => exact ⟨h::a, [], 1, stop (by simp [matchTops, heads]), rfl, by omega⟩
      | cons k b =>
        by_cases e : h = k
        · subst k
          obtain ⟨t, u, n, hr, he, hn⟩ := ih b
          refine ⟨t, u, 1+n+1, again (by simp [matchTops, heads]) (.step rfl .done) hr, ?_, ?_⟩
          · simp [he]
          · simp; omega
        · exact ⟨h::a, k::b, 1, stop (by simp [matchTops, heads, e]), by simp [e], by omega⟩
  obtain ⟨t, u, n, hr, he, hn⟩ := aux x y
  have tail := then_run (clear_run (decide (x=y)::w) t u s) (other_run _ u s)
  have last : Runs finishMatch (w, t, u, s) (decide (x=y)::w, [], [], s)
      (1+(2*t.length+1+(2*u.length+1))) := by
    refine then_run ?_ tail
    rw [← he]
    cases t <;> cases u <;> exact .step rfl .done
  exact (then_run hr last).mono (by omega)

end B0013.Machine.Stack
