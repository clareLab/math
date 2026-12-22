module

public import B0013.RegisterSpan
public import B0013.UniformPolyFrom
public import B0013.PolyLists

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits

def scan (p : Bool × Word) (x : Bool) : Bool × Word :=
  (p.1 ^^ (x && p.2.headD false), p.2.tail)

def dot (c w : Word) : Bool := (c.foldl scan (false, w)).1

def advance (c w : Word) : Word := w.tail ++ [dot c w]

def read (c w : Word) (n : Nat) := ((advance c)^[n] w).headD false

theorem dot_poly : Poly (fun p : Word × Word => dot p.1 p.2) := by
  let body (q : Bool × (Bool × Word) × Bool) := scan q.2.1 q.2.2
  have work : Poly body := by
    have low : Poly (fun q : Bool × (Bool × Word) × Bool => q.2.1.2.headD false) :=
      (Bits.Poly.head false).comp Poly.snd.first.second
    have flag := Poly.snd.second.and low
    refine ((Poly.snd.first.first.eq flag).neg.pair
      (Poly.tail.comp Poly.snd.first.second)).congr ?_
    rintro ⟨_, ⟨b, w⟩, x⟩
    simp [body, scan]
    cases b <;> cases x <;> simp
  have fold := work.iter (by
    rintro _ ⟨b, w⟩ _
    simp [body, scan]
    omega)
  exact fold.first.comp ((Poly.const false).pair
    (((Poly.const false).pair Poly.snd).pair Poly.fst))

theorem advance_poly : Poly (fun p : Word × Word => advance p.1 p.2) :=
  (Poly.tail.comp Poly.snd).join dot_poly.singleton

theorem read_poly : Poly (fun p : (Word × Word) × Word => read p.1.1 p.1.2 p.2.length) := by
  let body (q : Word × Word × Bool) := advance q.1 q.2.1
  have work : Poly body := advance_poly.comp (Poly.fst.pair Poly.snd.first)
  have fold := work.iter (by
    intro c w b
    change width (advance c w) ≤ _
    simp [advance]
    omega)
  have run (w c count : Word) :
      count.foldl (fun u _ => advance c u) w = (advance c)^[count.length] w := by
    induction count generalizing w with
    | nil => rfl
    | cons b count ih =>
      simp only [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
  refine ((Bits.Poly.head false).comp
    (fold.comp (Poly.fst.first.pair (Poly.fst.second.pair Poly.snd)))).congr ?_
  rintro ⟨⟨c, w⟩, count⟩
  exact congrArg (fun z : Word => z.headD false) (run w c count)

def bit (x : ZMod 2) := decide (x = 1)

theorem dot_eq {s : Nat} (c v : Fin s → ZMod 2) :
    dot (List.ofFn fun i => bit (c i)) (List.ofFn fun i => bit (v i)) =
      bit (∑ i, c i * v i) := by
  have aux {m : Nat} (f g : Fin m → ZMod 2) (z : ZMod 2) :
      ((List.ofFn fun i => bit (f i)).foldl scan
        (bit z, List.ofFn fun i => bit (g i))).1 = bit (z + ∑ i, f i * g i) := by
    induction m generalizing z with
    | zero => simp
    | succ m ih =>
      have law : ∀ a b t : ZMod 2, (bit a ^^ (bit b && bit t)) = bit (a+b*t) := by decide
      rw [List.ofFn_succ, List.ofFn_succ, List.foldl_cons, Fin.sum_univ_succ]
      simp only [scan, List.headD_cons, List.tail_cons]
      rw [law]
      rw [← add_assoc]
      exact ih (fun i => f i.succ) (fun i => g i.succ) _
  simpa only [dot, zero_add, show bit 0 = false by decide] using aux c v 0

end B0013.Register
