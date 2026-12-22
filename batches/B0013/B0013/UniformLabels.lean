module

public import B0013.UniformControl

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

theorem Layout.varCount (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (Var h (m i) (n i))) :=
  (s.input.add (s.xVar h)).add ((s.uVar h).add (s.vVar h))

private def owner (n a b i : Nat) : Raw.QuantTag :=
  if decide (i < n) then (false, false) else
  if decide (i < n+a) then (false, true) else
  if decide (i < n+a+b) then (true, false) else (true, true)

private theorem classify {h m n : Nat} (w : Var h m n) :
    owner n (size (XVar h m)) (size (UVar h m)) (tag w) = quantTag w := by
  rcases w with (x|x)|(x|x)
  · change owner _ _ _ x.val = (false, false)
    simp [owner]
  · have lt : tag x < size (XVar h m) := (key x).isLt
    change owner _ _ _ (n + tag x) = (false, true)
    simp [owner, lt]
  · have lt : tag x < size (UVar h m) := (key x).isLt
    change owner _ _ _ (n + size (XVar h m) + tag x) = (true, false)
    simp [owner, lt]
    omega
  change owner _ _ _ (n + size (XVar h m) + (size (UVar h m) + tag x)) = (true, true)
  simp [owner]
  omega

theorem Layout.labels (s : Layout e m n) (h : Nat) :
    PolyFrom e (fun i => Wide.labels h (m i) (n i)) := by
  let T (i) := Var h (m i) (n i)
  have b := s.down T
  have j := counter e T
  have ty := b.input.add (b.xVar h)
  have row : PolyFrom (child e T) (fun p => quantTag p.2) := by
    refine ((j.lt b.input).ite (.const (false, false))
      ((j.lt ty).ite (.const (false, true))
        ((j.lt (ty.add (b.uVar h))).ite (.const (true, false)) (.const (true, true))))).congr
        (fun p => classify p.2)
  refine (PolyFrom.loop (F := T) (f := fun _ w => [quantTag w]) (s.varCount h) row.single).congr ?_
  intro i
  change (entries (T i)).flatMap (fun w => [quantTag w]) = (entries (T i)).map quantTag
  induction entries (T i) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end B0013.Wide.Uniform
