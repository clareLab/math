module

public import B0013.UniformDigits

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

open Numbered

variable {I A : Type} [Binary A] {e : I → A}
  {W : I → Type} [∀ i, Numbered (W i)] {m : I → Nat}

theorem PolyUnaryFrom.lit {x : I → Nat} (a : PolyUnaryFrom e x) (sign : Bool) :
    PolyFrom e (fun i => (x i, sign)) := a.nat.pair (.const _)

theorem PolyFrom.series {F : I → Type} [∀ i, Numbered (F i)]
    (f : ∀ i, F i → Rows (W i)) (len : PolyUnaryFrom e (fun i => size (F i)))
    (body : PolyFrom (child e F) (fun p => Wide.encode (f p.1 p.2))) :
    PolyFrom e (fun i => Wide.encode (each (F i) (f i))) := by
  refine (PolyFrom.loop (f := fun i j => Wide.encode (f i j)) len body).congr ?_
  intro i
  simp only [Wide.encode, each, List.map_flatMap]

theorem PolyFrom.constant {J : Type} [Numbered J] (f : ∀ i, J → Rows (W i))
    (body : ∀ j, PolyFrom e (fun i => Wide.encode (f i j))) :
    PolyFrom e (fun i => Wide.encode (each J (f i))) := by
  refine (PolyFrom.fixed (entries J) (f := fun i j => Wide.encode (f i j)) body).congr ?_
  intro i
  simp only [Wide.encode, each, List.map_flatMap]

theorem PolyFrom.cat {R S : ∀ i, Rows (W i)}
    (p : PolyFrom e (fun i => Wide.encode (R i))) (q : PolyFrom e (fun i => Wide.encode (S i))) :
    PolyFrom e (fun i => Wide.encode (R i ++ S i)) :=
  (p.join q).congr fun _ => (List.map_append ..).symm

theorem PolyFrom.tailKeys {J : Type} [Numbered J] (f : ∀ i, J → W i) (sign : Bool)
    (build : ∀ j, PolyUnaryFrom e (fun i => tag (f i j))) :
    PolyFrom e (fun i => (anyOf J (fun j => (f i j, sign))).map fun l => (tag l.1, l.2)) := by
  refine (PolyFrom.fixedMap (entries J) (f := fun i j => (tag (f i j), sign))
    (fun j => (build j).lit sign)).congr ?_
  intro i
  rw [anyOf, List.map_map]
  rfl

theorem chainProgram {B : I → Type} [∀ i, Numbered (B i)]
    (c : ∀ i, Address.SelectorVar (m i) → B i)
    (dim : PolyUnaryFrom e m) {b : I → Nat} (base : PolyUnaryFrom e b)
    (eq : ∀ i j, tag (c i j) = b i + tag j) :
    PolyFrom e (fun i => Wide.encode (chainRows (c i))) := by
  simp only [chainRows]
  apply PolyFrom.cat
  · have last : PolyUnaryFrom e (fun i => tag (c i (.inr (Fin.last (m i))))) :=
      (base.add (dim.add dim)).congr fun i => (eq i (.inr (Fin.last (m i)))).symm
    exact (last.lit false).single.single
  apply PolyFrom.series (F := fun i => Fin (m i)) _ dim
  let T (i) := Fin (m i)
  have j := counter e T
  have a : PolyUnaryFrom (child e T) (fun z => tag (c z.1 (.inr z.2.castSucc))) :=
    ((base.down T).add ((dim.down T).add j)).congr (fun z => (eq z.1 (.inr z.2.castSucc)).symm)
  have u : PolyUnaryFrom (child e T) (fun z => tag (c z.1 (.inl z.2))) :=
    ((base.down T).add j).congr (fun z => (eq z.1 (.inl z.2)).symm)
  have v : PolyUnaryFrom (child e T) (fun z => tag (c z.1 (.inr z.2.succ))) :=
    ((base.down T).add ((dim.down T).add (j.add (.const 1)))).congr
      (fun z => (eq z.1 (.inr z.2.succ)).symm)
  exact ((a.lit false).triple (u.lit true) (v.lit true)).single

end B0013.Wide.Uniform
