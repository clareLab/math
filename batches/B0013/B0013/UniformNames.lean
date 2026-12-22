module

public import B0013.UniformArith

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

structure Layout (e : I → A) (m n : I → Nat) : Prop where
  side : PolyUnaryFrom e m
  input : PolyUnaryFrom e n
  pos : ∀ i, 0 < m i

theorem Layout.down (s : Layout e m n) (F : I → Type) [∀ i, Numbered (F i)] :
    Layout (child e F) (fun p => m p.1) (fun p => n p.1) :=
  ⟨s.side.down F, s.input.down F, fun p => s.pos p.1⟩

theorem Layout.selectorVar (s : Layout e m n) :
    PolyUnaryFrom e (fun i => size (Address.SelectorVar (m i))) :=
  s.side.add (s.side.add (.const 1))

theorem Layout.xVar (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (XVar h (m i))) :=
  (PolyUnaryFrom.const (size (Digit h))).mul s.selectorVar

theorem Layout.column (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (Cell h (m i))) := s.side.pow (h+1)

theorem Layout.uVar (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (UVar h (m i))) :=
  (PolyUnaryFrom.const h).mul (s.column h)

theorem Layout.vBlock (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => 1+(h+1)*(1+size (Address.SelectorVar (m i)))) :=
  (PolyUnaryFrom.const 1).add
    ((PolyUnaryFrom.const (h+1)).mul ((PolyUnaryFrom.const 1).add s.selectorVar))

theorem Layout.vVar (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => size (VVar h (m i))) :=
  (s.side.add (.const 1)).add ((PolyUnaryFrom.const h).mul (s.vBlock h))

theorem Layout.ask (s : Layout e m n) (d : Digit h) {t : ∀ i, Address.SelectorVar (m i)}
    (p : PolyUnaryFrom e (fun i => tag (t i))) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.ask (d, t i))) :=
  s.input.add (p.add (s.selectorVar.mul (.const (tag d))))

theorem Layout.answer (s : Layout e m n) {v : ∀ i, VVar h (m i)}
    (p : PolyUnaryFrom e (fun i => tag (v i))) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (v i))) :=
  (s.input.add (s.xVar h)).add ((s.uVar h).add p)

theorem Layout.disable (s : Layout e m n) (h : Nat) {g : ∀ i, Fin (m i)}
    (p : PolyUnaryFrom e (fun i => (g i).val)) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (Wide.disable (g i)))) :=
  s.answer (v := fun i => Wide.disable (g i)) p

theorem Layout.extra (s : Layout e m n) (h : Nat) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (Wide.extra h (m i)))) :=
  s.answer (v := fun i => Wide.extra h (m i)) (s.side.add (.const 0))

theorem Layout.useTable (s : Layout e m n) (t : Fin h) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (Wide.useTable t))) :=
  s.answer (v := fun _ => Wide.useTable t)
    ((s.side.add (.const 1)).add ((PolyUnaryFrom.const 0).add ((s.vBlock h).mul (.const t.val))))

theorem Layout.axis (s : Layout e m n) (t : Fin h) (j : Fin (h+1)) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (Wide.axis t j))) :=
  s.answer (v := fun _ => Wide.axis t j)
    ((s.side.add (.const 1)).add (((PolyUnaryFrom.const 1).add
      ((PolyUnaryFrom.const 0).add
        (((PolyUnaryFrom.const 1).add s.selectorVar).mul (.const j.val)))).add
        ((s.vBlock h).mul (.const t.val))))

theorem Layout.digit (s : Layout e m n) (t : Fin h) (j : Fin (h+1))
    {b : ∀ i, Address.SelectorVar (m i)} (p : PolyUnaryFrom e (fun i => tag (b i))) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.answer (Wide.digit t j (b i)))) :=
  s.answer (v := fun i => Wide.digit t j (b i))
    ((s.side.add (.const 1)).add (((PolyUnaryFrom.const 1).add
      (((PolyUnaryFrom.const 1).add p).add
        (((PolyUnaryFrom.const 1).add s.selectorVar).mul (.const j.val)))).add
        ((s.vBlock h).mul (.const t.val))))

theorem Layout.cell (s : Layout e m n) (t : Fin h)
    {z : ∀ i, Cell h (m i)} (p : PolyUnaryFrom e (fun i => tag (z i))) :
    PolyUnaryFrom e (fun i => tag (A := Var h (m i) (n i)) (Wide.cell (t, z i))) :=
  (s.input.add (s.xVar h)).add (p.add ((s.column h).mul (.const t.val)))

end B0013.Wide.Uniform
