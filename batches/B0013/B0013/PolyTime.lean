module

public import B0013.BitProgram

@[expose] public section

namespace B0013.Bits

open Polynomial

namespace Poly

variable {A B D E : Type} [Binary A] [Binary B] [Binary D] [Binary E]

theorem first {f : D → A × B} (h : Poly f) : Poly (fun x => (f x).1) := fst.comp h

theorem second {f : D → A × B} (h : Poly f) : Poly (fun x => (f x).2) := snd.comp h

theorem eq [DecidableEq B] {f g : A → B} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := equal.comp (hf.pair hg)

theorem ite {c : A → Bool} {f g : A → B} (hc : Poly c) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if c x then f x else g x) := mux.comp (hc.pair (hf.pair hg))

theorem neg {f : A → Bool} (hf : Poly f) : Poly (fun x => !f x) := by
  refine (hf.ite (const false) (const true)).congr ?_
  intro x
  cases f x <;> rfl

theorem or {f g : A → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x || g x) := by
  refine (hf.ite (const true) hg).congr ?_
  intro x
  cases f x <;> rfl

theorem and {f g : A → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x && g x) := by
  refine (hf.ite hg (const false)).congr ?_
  intro x
  cases f x <;> rfl

theorem any {pred : E × A → Bool} (hp : Poly pred) :
    Poly (fun p : E × List A => p.2.any (fun a => pred (p.1, a))) := by
  let step (q : E × Bool × A) := q.2.1 || pred (q.1, q.2.2)
  have body : Poly step := snd.first.or (hp.comp (fst.pair snd.second))
  have folded := body.iter (fun _ _ _ => by rw [width_bit]; omega)
  refine (folded.comp (fst.pair ((const false).pair snd))).congr ?_
  rintro ⟨e, xs⟩
  have aux (b : Bool) : xs.foldl (fun s a => step (e, s, a)) b =
      (b || xs.any fun a => pred (e, a)) := by
    induction xs generalizing b with
    | nil => simp
    | cons a xs ih => simp only [List.foldl_cons, ih, step, List.any_cons, Bool.or_assoc]
  simpa [loop] using aux false

theorem all {pred : E × A → Bool} (hp : Poly pred) :
    Poly (fun p : E × List A => p.2.all (fun a => pred (p.1, a))) := by
  refine hp.neg.any.neg.congr ?_
  intro p
  simp [List.not_any_eq_all_not]

theorem singleton {f : A → B} (hf : Poly f) : Poly (fun x => [f x]) :=
  cons.comp (hf.pair (const []))

theorem map {f : A → B} (hf : Poly f) : Poly (List.map f) := by
  refine hf.singleton.flatMap.congr ?_
  intro xs
  induction xs <;> simp [*]

theorem flatten : Poly (@List.flatten A) := by
  refine ident.flatMap.congr ?_
  intro xs
  rw [List.flatten_eq_flatMap]

theorem decodeD (a : A) : Poly (fun w : Word => (decode w).getD a) := by
  refine (parse a).second.congr ?_
  intro w
  cases h : (decode w : Option A) <;> simp [unpack, h]

theorem parsed {f : A → B} (hf : Poly f) (a : A) (b : B) :
    Poly (fun w : Word => ((decode w).map f).getD b) := by
  have hp := parse a
  refine (hp.first.ite (hf.comp hp.second) (const b)).congr ?_
  intro w
  cases hd : (decode w : Option A) <;> simp [unpack, hd]

end Poly

end B0013.Bits
