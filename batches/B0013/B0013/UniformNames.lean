module

public import B0013.UniformArith

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A} {m n : I → Nat} {h : Nat}

structure Layout (e : I → A) (m n : I → Nat) : Prop where
  side : Small e m
  input : Small e n
  pos : ∀ i, 0 < m i

theorem Layout.down (s : Layout e m n) (F : I → Type) [∀ i, Numbered (F i)] :
    Layout (child e F) (fun p => m p.1) (fun p => n p.1) :=
  ⟨s.side.down F, s.input.down F, fun p => s.pos p.1⟩

theorem Layout.track (s : Layout e m n) :
    Small e (fun i => size (Address.Track (m i))) :=
  s.side.add (s.side.add (.const 1))

theorem Layout.early (s : Layout e m n) (h : Nat) :
    Small e (fun i => size (Choice h (m i))) :=
  (Small.const (size (Digit h))).mul s.track

theorem Layout.column (s : Layout e m n) (h : Nat) :
    Small e (fun i => size (Cell h (m i))) := s.side.pow (h+1)

theorem Layout.tables (s : Layout e m n) (h : Nat) :
    Small e (fun i => size (Tables h (m i))) :=
  (Small.const h).mul (s.column h)

theorem Layout.request (s : Layout e m n) (h : Nat) :
    Small e (fun i => 1+(h+1)*(1+size (Address.Track (m i)))) :=
  (Small.const 1).add ((Small.const (h+1)).mul ((Small.const 1).add s.track))

theorem Layout.late (s : Layout e m n) (h : Nat) :
    Small e (fun i => size (Proof h (m i))) :=
  (s.side.add (.const 1)).add ((Small.const h).mul (s.request h))

theorem Layout.ask (s : Layout e m n) (d : Digit h) {t : ∀ i, Address.Track (m i)}
    (p : Small e (fun i => tag (t i))) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.ask (d, t i))) :=
  s.input.add (p.add (s.track.mul (.const (tag d))))

theorem Layout.answer (s : Layout e m n) {v : ∀ i, Proof h (m i)}
    (p : Small e (fun i => tag (v i))) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (v i))) :=
  (s.input.add (s.early h)).add ((s.tables h).add p)

theorem Layout.disable (s : Layout e m n) (h : Nat) {g : ∀ i, Fin (m i)}
    (p : Small e (fun i => (g i).val)) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (Wide.disable (g i)))) :=
  s.answer (v := fun i => Wide.disable (g i)) p

theorem Layout.escape (s : Layout e m n) (h : Nat) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (Wide.escape h (m i)))) :=
  s.answer (v := fun i => Wide.escape h (m i)) (s.side.add (.const 0))

theorem Layout.useTable (s : Layout e m n) (t : Fin h) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (Wide.useTable t))) :=
  s.answer (v := fun _ => Wide.useTable t)
    ((s.side.add (.const 1)).add ((Small.const 0).add ((s.request h).mul (.const t.val))))

theorem Layout.axis (s : Layout e m n) (t : Fin h) (j : Fin (h+1)) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (Wide.axis t j))) :=
  s.answer (v := fun _ => Wide.axis t j)
    ((s.side.add (.const 1)).add (((Small.const 1).add
      ((Small.const 0).add (((Small.const 1).add s.track).mul (.const j.val)))).add
        ((s.request h).mul (.const t.val))))

theorem Layout.digit (s : Layout e m n) (t : Fin h) (j : Fin (h+1))
    {b : ∀ i, Address.Track (m i)} (p : Small e (fun i => tag (b i))) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.answer (Wide.digit t j (b i)))) :=
  s.answer (v := fun i => Wide.digit t j (b i))
    ((s.side.add (.const 1)).add (((Small.const 1).add
      (((Small.const 1).add p).add (((Small.const 1).add s.track).mul (.const j.val)))).add
        ((s.request h).mul (.const t.val))))

theorem Layout.cell (s : Layout e m n) (t : Fin h)
    {z : ∀ i, Cell h (m i)} (p : Small e (fun i => tag (z i))) :
    Small e (fun i => tag (A := Wire h (m i) (n i)) (Wide.cell (t, z i))) :=
  (s.input.add (s.early h)).add (p.add ((s.column h).mul (.const t.val)))

end B0013.Wide.Uniform
