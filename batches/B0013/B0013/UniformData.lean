module

public import B0013.UniformLabels

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

variable {I A : Type} [Binary A] {e : I → A} {M n : I → Nat}
  [∀ i, NeZero (M i)] {f : ∀ i, Three (n i) (M i)}

omit [∀ i, NeZero (M i)] in
theorem wordAt (read : PolyFrom e (fun i => source (f i))) (j : ∀ i, Fin (M i))
    (index : PolyUnaryFrom e (fun i => (j i).val)) (l : Fin 3) :
    PolyFrom e (fun i => ((f i (j i) l).1.val, !(f i (j i) l).2)) := by
  let row (i) (t : Fin (M i)) (u : Fin 3) : Literal :=
    ((f i t u).1.val, (f i t u).2)
  have pick := PolyFrom.atIndex (fun i t => (List.finRange 3).map (row i t)) read j index []
  have value := PolyFrom.atIndex (fun i => row i (j i)) pick (fun _ => l) (.const l.val) (0, false)
  exact (value.map Poly.fst).pair ((value.map Poly.snd).map Poly.ident.neg)

theorem dataProgram (h : Nat)
    (layout : Layout e (fun i => side h (M i)) n)
    (len : PolyUnaryFrom e M) (read : PolyFrom e (fun i => source (f i))) :
    PolyFrom e (fun i => Wide.encode (dataRows (negate h (f i)))) := by
  let T (i) := TermIndex h (side h (M i))
  unfold dataRows
  apply PolyFrom.series (F := T) _ (layout.keys h)
  apply PolyFrom.constant
  intro l
  have b := layout.down T
  have x := counter e T
  have val := wordAt (f := fun z : Sigma T => f z.1) (read.down T)
    (fun z => index h (M z.1) z.2)
    (x.mod (len.down T) (fun _ => NeZero.pos _)) l
  have g := b.groupId (h := h) (z := fun z => z.2) x
  have off := b.disable h (g := fun z => z.2.1) g
  have tabs := PolyFrom.tailKeys (W := fun z : Sigma T => Var h (side h (M z.1)) (n z.1))
    (fun z t => Wide.cell (t, z.2.2 t)) false (fun t =>
      b.cell t (z := fun z => z.2.2 t) (b.tableId (z := fun z => z.2) x t))
  exact (val.cons ((off.lit true).cons tabs)).single

theorem emitProgram (h : Nat) (size : PolyUnaryFrom e n) (len : PolyUnaryFrom e M)
    (read : PolyFrom e (fun i => source (f i))) :
    PolyFrom e (fun i => Bits.encode (toInstance (negate h (f i)))) := by
  have layout : Layout e (fun i => side h (M i)) n :=
    ⟨len.side h, size, fun i => side_pos h _⟩
  have rows := (layout.startRows h).cat
    ((layout.guardRows h).cat ((layout.groupRows h).cat (dataProgram h layout len read)))
  exact ((layout.labels h).pair rows).map Poly.pack

end B0013.Wide.Uniform
