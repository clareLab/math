module

public import B0189.Spectrum.Operations

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

def classicalSetoid : Setoid Graph where
  r G H := ClassicalCohomomorphism G H ∧ ClassicalCohomomorphism H G
  iseqv := ⟨fun _ => ⟨⟨id, fun _ _ => id⟩, ⟨id, fun _ _ => id⟩⟩, fun h => h.symm,
    fun h h' => ⟨classical_trans h.1 h'.1, classical_trans h'.2 h.2⟩⟩

def GraphClass := Quotient classicalSetoid

def graphClass (G : Graph) : GraphClass := Quotient.mk classicalSetoid G

theorem graphClass_eq {G H : Graph} :
    graphClass G = graphClass H ↔ ClassicalCohomomorphism G H ∧ ClassicalCohomomorphism H G :=
  Quotient.eq

theorem exists_graph (x : GraphClass) : ∃ G, x = graphClass G :=
  Quotient.inductionOn x (fun G => ⟨G, rfl⟩)

namespace GraphClass

variable {ι κ : Type}

structure Labelling (G : Graph) (ι : Type) where
  e : Fin G.n ≃ ι
  rel : ι → ι → Prop
  iff_rel : ∀ i j, G.rel i j ↔ rel (e i) (e j)

def vertices (G : Graph) : Labelling G (Fin G.n) :=
  ⟨Equiv.refl _, G.rel, fun _ _ => Iff.rfl⟩

def sumRelation (r : ι → ι → Prop) (s : κ → κ → Prop) : ι ⊕ κ → ι ⊕ κ → Prop
  | .inl x, .inl y => r x y
  | .inr x, .inr y => s x y
  | _, _ => False

variable {G H : Graph}

def Labelling.sum (u : Labelling G ι) (v : Labelling H κ) :
    Labelling (disjointUnion G H) (ι ⊕ κ) where
  e := (sumEquiv G H).trans (Equiv.sumCongr u.e v.e)
  rel := sumRelation u.rel v.rel
  iff_rel i j := by
    change sumRel G H (sumEquiv G H i) (sumEquiv G H j) ↔ _
    rw [Equiv.trans_apply, Equiv.trans_apply]
    cases sumEquiv G H i <;> cases sumEquiv G H j <;>
      simp [sumRel, sumRelation, u.iff_rel, v.iff_rel]

def Labelling.prod (u : Labelling G ι) (v : Labelling H κ) :
    Labelling (strongProduct G H) (ι × κ) where
  e := (productEquiv G H).trans (Equiv.prodCongr u.e v.e)
  rel x y := u.rel x.1 y.1 ∧ v.rel x.2 y.2
  iff_rel i j := (productEquiv_rel G H i j).trans
    (and_congr (u.iff_rel _ _) (v.iff_rel _ _))

theorem Labelling.eq (u : Labelling G ι) (v : Labelling H κ) (f : ι ≃ κ)
    (hf : ∀ i j, u.rel i j ↔ v.rel (f i) (f j)) : graphClass G = graphClass H := by
  refine graphClass_eq.mpr ⟨classical_of_relations u.e v.e u.rel v.rel u.iff_rel v.iff_rel f
    (fun i j => (hf i j).mpr), classical_of_relations v.e u.e v.rel u.rel v.iff_rel u.iff_rel
      f.symm (fun i j h => ?_)⟩
  simpa using (hf _ _).mp h

theorem sum_comm (G H : Graph) :
    graphClass (disjointUnion G H) = graphClass (disjointUnion H G) := by
  refine ((vertices G).sum (vertices H)).eq ((vertices H).sum (vertices G))
    (Equiv.sumComm _ _) ?_
  intro i j
  cases i <;> cases j <;> exact Iff.rfl

theorem prod_comm (G H : Graph) :
    graphClass (strongProduct G H) = graphClass (strongProduct H G) :=
  ((vertices G).prod (vertices H)).eq ((vertices H).prod (vertices G))
    (Equiv.prodComm _ _) (fun _ _ => and_comm)

end GraphClass

end B0189

end
