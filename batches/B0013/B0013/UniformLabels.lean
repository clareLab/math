module

public import B0013.UniformControl

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

theorem Layout.wires (s : Layout e m n) (h : Nat) :
    Small e (fun i => size (Wire h (m i) (n i))) :=
  (s.input.add (s.early h)).add ((s.tables h).add (s.late h))

private def owner (n a b i : Nat) : Raw.Colour :=
  if decide (i < n) then (false, false) else
  if decide (i < n+a) then (false, true) else
  if decide (i < n+a+b) then (true, false) else (true, true)

private theorem classify {h m n : Nat} (w : Wire h m n) :
    owner n (size (Choice h m)) (size (Tables h m)) (tag w) = colour w := by
  rcases w with (x|x)|(x|x)
  · change owner _ _ _ x.val = (false, false)
    simp [owner]
  · have lt : tag x < size (Choice h m) := (key x).isLt
    change owner _ _ _ (n + tag x) = (false, true)
    simp [owner, lt]
  · have lt : tag x < size (Tables h m) := (key x).isLt
    change owner _ _ _ (n + size (Choice h m) + tag x) = (true, false)
    simp [owner, lt]
    omega
  change owner _ _ _ (n + size (Choice h m) + (size (Tables h m) + tag x)) = (true, true)
  simp [owner]
  omega

theorem Layout.labels (s : Layout e m n) (h : Nat) :
    On e (fun i => Wide.labels h (m i) (n i)) := by
  let T (i) := Wire h (m i) (n i)
  have b := s.down T
  have j := counter e T
  have ty := b.input.add (b.early h)
  have row : On (child e T) (fun p => colour p.2) := by
    refine ((j.lt b.input).ite (.const (false, false))
      ((j.lt ty).ite (.const (false, true))
        ((j.lt (ty.add (b.tables h))).ite (.const (true, false)) (.const (true, true))))).congr
        (fun p => classify p.2)
  refine (On.loop (F := T) (f := fun _ w => [colour w]) (s.wires h) row.single).congr ?_
  intro i
  change (entries (T i)).flatMap (fun w => [colour w]) = (entries (T i)).map colour
  induction entries (T i) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end B0013.Wide.Uniform
