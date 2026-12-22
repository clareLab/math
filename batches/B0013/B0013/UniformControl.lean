module

public import B0013.UniformChains

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

theorem Layout.startRows (s : Layout e m n) (h : Nat) :
    PolyFrom e (fun i => Wide.encode (Wide.startRows h (m i) (n i))) := by
  unfold Wide.startRows
  apply PolyFrom.constant
  intro c
  apply PolyFrom.cat
  · have key := s.ask c (t := fun _ => .inr 0) (s.side.add (.const 0))
    exact (key.lit true).single.single
  apply chainProgram _ s.side (s.input.add (s.selectorVar.mul (.const (tag c))))
  intro i j
  change n i + (tag j + size (Address.SelectorVar (m i)) * tag c) =
    (n i + size (Address.SelectorVar (m i)) * tag c) + tag j
  ac_rfl

theorem Layout.groupRows (s : Layout e m n) (h : Nat) :
    PolyFrom e (fun i => Wide.encode (Wide.groupRows h (m i) (n i))) := by
  unfold Wide.groupRows
  let T (i) := Fin (m i)
  apply PolyFrom.series (F := T) _ s.side
  have b := s.down T
  have i := counter e T
  have g := b.ask (group h) (t := fun z => .inl z.2) i
  have u := b.disable h (g := fun z => z.2) i
  exact ((g.lit false).triple (u.lit false) ((b.extra h).lit true)).single

theorem Layout.witnessRows (s : Layout e m n) (t : Fin h) (j : Fin (h+1)) :
    PolyFrom e (fun i => Wide.encode (Wide.witnessRows (n := n i) (m := m i) t j)) := by
  unfold Wide.witnessRows
  refine PolyFrom.cat ?_ (PolyFrom.cat ?_ ?_)
  · have v := s.digit t j (b := fun _ => .inr 0) (s.side.add (.const 0))
    exact (((s.useTable t).lit false).cons (v.lit true).single).single
  · let z (i) : Address.SelectorVar (m i) := .inl ⟨0, s.pos i⟩
    have low := s.digit t j (b := z) (.const 0)
    apply chainProgram _ s.side low
    intro i u
    let a := size (Address.SelectorVar (m i))
    let l := n i + size (XVar h (m i))
    let r := size (UVar h (m i))
    let c := (1+(h+1)*(1+a))*t.val
    let d := (1+a)*j.val
    change l+(r+((m i+1) + ((1+((1+tag u)+d))+c))) =
      l+(r+((m i+1) + ((1+((1+0)+d))+c))) + tag u
    omega
  let T (i) := Fin (m i)
  apply PolyFrom.series (F := T) _ s.side
  have b := s.down T
  have i := counter e T
  have u := b.digit t j (b := fun z => .inl z.2) i
  have p := b.ask (slot t j) (t := fun z => .inl z.2) i
  exact (((b.axis t j).lit false).triple (u.lit false) (p.lit false)).single

theorem Layout.tableRows (s : Layout e m n) (t : Fin h) :
    PolyFrom e (fun i => Wide.encode (Wide.tableRows (n := n i) (m := m i) t)) := by
  unfold Wide.tableRows
  refine PolyFrom.cat ?_ (PolyFrom.cat (PolyFrom.constant _ (s.witnessRows t)) ?_)
  · have xs := PolyFrom.tailKeys (W := fun i => Var h (m i) (n i))
      (fun _ j => Wide.answer (Wide.axis t j)) true (s.axis t)
    exact (((s.useTable t).lit false).cons xs).single
  let T (i) := Cell h (m i)
  apply PolyFrom.series (F := T) _ (s.column h)
  have b := s.down T
  have idx := counter e T
  have u := b.cell t (z := fun p => p.2) idx
  have xs := PolyFrom.tailKeys (W := fun z : Sigma T => Var h (m z.1) (n z.1))
    (fun z j => Wide.answer (Wide.digit t j (.inl (z.2 j)))) false
    (fun j => b.digit t j (b := fun z => .inl (z.2 j))
      (b.coordinate (h := h) (z := fun z => z.2) idx j))
  exact ((u.lit true).cons xs).single

theorem Layout.guardRows (s : Layout e m n) (h : Nat) :
    PolyFrom e (fun i => Wide.encode (Wide.guardRows h (m i) (n i))) := by
  unfold Wide.guardRows
  refine PolyFrom.cat ?_ (PolyFrom.constant _ s.tableRows)
  have xs := PolyFrom.tailKeys (W := fun i => Var h (m i) (n i))
    (fun _ t => Wide.answer (Wide.useTable t)) true s.useTable
  exact (((s.extra h).lit false).cons xs).single

end B0013.Wide.Uniform
