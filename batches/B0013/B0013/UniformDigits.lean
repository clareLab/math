module

public import B0013.UniformNames

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

private theorem entry {B : Type} [Numbered B] (f : Fin h → B) (j : Fin h) :
    tag (f j) = tag f / (size B)^j.val % size B := by
  let v : Fin (size B ^ h) := key f
  have eq : key.symm v = f := Equiv.symm_apply_apply _ _
  have eq' : key (f j) = finFunctionFinEquiv.symm v j := by
    rw [← eq]
    exact Equiv.apply_symm_apply _ _
  exact congrArg Fin.val eq'

private theorem left {B C : Type} [Numbered B] [Numbered C] (z : B × C) :
    tag z.1 = tag z / size C := by
  let v : Fin (size B * size C) := key z
  have eq : key.symm v = z := Equiv.symm_apply_apply _ _
  have eq' : key z.1 = (finProdFinEquiv.symm v).1 := by
    rw [← eq]
    exact Equiv.apply_symm_apply _ _
  exact congrArg Fin.val eq'

private theorem right {B C : Type} [Numbered B] [Numbered C] (z : B × C) :
    tag z.2 = tag z % size C := by
  let v : Fin (size B * size C) := key z
  have eq : key.symm v = z := Equiv.symm_apply_apply _ _
  have eq' : key z.2 = (finProdFinEquiv.symm v).2 := by
    rw [← eq]
    exact Equiv.apply_symm_apply _ _
  exact congrArg Fin.val eq'

theorem Layout.pick (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (CellTuple h (m i))) := (s.column h).pow h

theorem Layout.keys (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (TermIndex h (m i))) := s.side.mul (s.pick h)

theorem Layout.groupId (s : Layout e m n) {z : ∀ i, TermIndex h (m i)}
    (p : PolyUnaryFrom e (fun i => tag (z i))) :
    PolyUnaryFrom e (fun i => (z i).1.val) := by
  have pos (i) : 0 < size (CellTuple h (m i)) := Nat.pow_pos (Nat.pow_pos (s.pos i))
  exact (p.div (s.pick h) pos).congr (fun i => (left (z i)).symm)

theorem Layout.tableId (s : Layout e m n) {z : ∀ i, TermIndex h (m i)}
    (p : PolyUnaryFrom e (fun i => tag (z i))) (t : Fin h) :
    PolyUnaryFrom e (fun i => tag ((z i).2 t)) := by
  have pos (i) : 0 < size (Cell h (m i)) := Nat.pow_pos (s.pos i)
  have pick : PolyUnaryFrom e (fun i => tag (z i).2) :=
    (p.mod (s.pick h) (fun i => Nat.pow_pos (pos i))).congr (fun i => (right (z i)).symm)
  exact ((pick.div ((s.column h).pow t.val) (fun i => Nat.pow_pos (pos i))).mod
    (s.column h) pos).congr (fun i => (entry (z i).2 t).symm)

theorem Layout.coordinate (s : Layout e m n) {z : ∀ i, Cell h (m i)}
    (p : PolyUnaryFrom e (fun i => tag (z i))) (j : Fin (h+1)) :
    PolyUnaryFrom e (fun i => (z i j).val) :=
  ((p.div (s.side.pow j.val) (fun i => Nat.pow_pos (s.pos i))).mod s.side s.pos).congr
    (fun i => (entry (z i) j).symm)

end B0013.Wide.Uniform
