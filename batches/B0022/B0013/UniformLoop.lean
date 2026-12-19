module

public import B0013.WideRows
public import B0013.PolyLists

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

def unary (n : Nat) : Word := List.replicate n false

@[simp] theorem length_unary (n) : (unary n).length = n := by simp [unary]

theorem duplicate {A : Type} [Binary A] :
    Poly (fun q : A × List Word => q.2.map fun b => (q.1, b)) := by
  let step (q : A × List (A × Word) × Word) := (q.1, q.2.2) :: q.2.1
  have body : Poly step := (Poly.fst.pair Poly.snd.second).prepend Poly.snd.first
  have fold := body.iterAdd (Polynomial.X + 1) (by
    intro e s b
    simp [step]
    omega)
  refine (Poly.rev.comp (fold.comp (Poly.fst.pair ((Poly.const []).pair Poly.snd)))).congr ?_
  rintro ⟨e, xs⟩
  have go (s : List (A × Word)) : xs.foldl (fun s a => (e, a)::s) s =
      (xs.map (fun x => (e, x))).reverse ++ s := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih => simp [ih]
  simp [loop, step, go]

def tick (p : Word × (Word × List Word) × Bool) : Word × List Word :=
  (p.2.1.1.tail, p.2.1.1.tail.take p.1.length :: p.2.1.2)

theorem enumeration : Poly (fun x : Word => (List.range x.length).map unary) := by
  have body : Poly tick :=
    let next := Poly.tail.comp Poly.snd.first.first
    next.pair ((Poly.take.comp (Poly.fst.pair next)).prepend Poly.snd.first.second)
  have fold := body.iterAdd (Polynomial.X + 1) (by
    rintro e ⟨w, acc⟩ bit
    simp [tick]
    omega)
  have go (w l : Word) (s : List Word) (le : l.length ≤ w.length) :
      (l.foldl (fun p b => tick (w, p, b)) (unary l.length, s)).2 =
        (List.range l.length).map unary ++ s := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      have short : l.length ≤ w.length := (Nat.le_succ _).trans le
      have e : tick (w, (unary (l.length+1), s), a) = (unary l.length, unary l.length::s) := by
        simp [tick, unary, List.replicate_succ, short]
      rw [List.length_cons, List.foldl_cons, e, ih _ short, List.range_succ, List.map_append]
      simp
  have initial : Poly (fun x : Word => unary x.length) :=
    Poly.copies.comp (Poly.ident.pair (Poly.const false))
  refine (fold.second.comp (Poly.ident.pair
    ((initial.pair (Poly.const ([] : List Word))).pair Poly.ident))).congr ?_
  intro w
  simpa only [loop, id_eq, List.append_nil] using go w w [] le_rfl

end B0013.Wide.Uniform
