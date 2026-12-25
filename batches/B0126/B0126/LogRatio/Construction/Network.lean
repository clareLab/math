module

public import B0126.LogRatio.Construction.Parameters
public import B0073.LazebnikUstimenko.Neighbor

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable (p k : ℕ) [Fact p.Prime]

abbrev codingField : Type := GaloisField p (2 * exponent p k)

instance : Fintype (codingField p k) := Fintype.ofFinite _

theorem card_codingField : Fintype.card (codingField p k) = fieldOrder p k := by
  have := exponent_pos (p := p) (k := k)
  rw [Fintype.card_eq_nat_card, GaloisField.card p _ (by omega)]
  unfold fieldOrder baseOrder
  ring

def label : Fin (fieldOrder p k) ≃ codingField p k :=
  (Fintype.equivFinOfCardEq (card_codingField p k)).symm

abbrev LeftVertex : Type := {l : Fin (k + 1) → codingField p k // coordinate l 1 = coordinate l 2}

abbrev RightVertex : Type := {r : Fin (k + 1) → codingField p k // coordinate r 1 = 0}

abbrev BaseVertex : Type := LazebnikUstimenkoVertex (codingField p k) k

def colorIndex : BaseVertex p k → Fin (fieldOrder p k)
  | .inl l => (label p k).symm (coordinate l.1 0 ^ baseOrder p k)
  | .inr r => (label p k).symm (coordinate r.1 0)

def baseRight (x : LeftVertex p k × Fin (fieldOrder p k)) : RightVertex p k :=
  rightNeighborVertex x.1.1 (label p k x.2)

def IsDeletedCell (i j : ℕ) : Prop :=
  (i < earlyCount p k ∧ lateStart p k ≤ j ∧ i + (fieldOrder p k - 1 - j) + 2 ≤ earlyCount p k) ∨
    (j < earlyCount p k ∧ lateStart p k ≤ i ∧ j + (fieldOrder p k - 1 - i) + 2 ≤ earlyCount p k)

def IsDeleted (x : LeftVertex p k × Fin (fieldOrder p k)) : Prop :=
  IsDeletedCell p k (colorIndex p k (.inl x.1)).val x.2.val

abbrev Demand : Type := {x : LeftVertex p k × Fin (fieldOrder p k) // IsDeleted p k x}

abbrev CoreBaseEdge : Type := {x : LeftVertex p k × Fin (fieldOrder p k) // ¬IsDeleted p k x}

abbrev IsMiddle (t : ℕ) : Prop := earlyCount p k ≤ t ∧ t < lateStart p k

abbrev MiddleVertex : Type := {v : BaseVertex p k // IsMiddle p k (colorIndex p k v).val}

abbrev PathIndex : Type := MiddleVertex p k × Bool × Fin (earlyCount p k)

abbrev Vertex : Type :=
  BaseVertex p k ⊕ Unit ⊕ (PathIndex p k × Fin (pathLength k - 1)) ⊕ (Demand p k × Bool)

abbrev Edge : Type := CoreBaseEdge p k ⊕ (PathIndex p k × Fin (pathLength k)) ⊕ (Demand p k × Bool)

def pathVertex (π : PathIndex p k) (t : ℕ) : Vertex p k :=
  if h₀ : t = 0 then .inl π.1.1
  else if h : t < pathLength k then .inr (.inr (.inl (π, ⟨t - 1, by omega⟩)))
  else .inr (.inl ())

def leaf (d : Demand p k) (b : Bool) : Vertex p k := .inr (.inr (.inr (d, b)))

def earlyEnd (d : Demand p k) : BaseVertex p k :=
  if (colorIndex p k (.inl d.1.1)).val < earlyCount p k then .inl d.1.1
  else .inr (baseRight p k d.1)

def lateEnd (d : Demand p k) : BaseVertex p k :=
  if (colorIndex p k (.inl d.1.1)).val < earlyCount p k then .inr (baseRight p k d.1)
  else .inl d.1.1

def edgeEnds : Edge p k → Vertex p k × Vertex p k
  | .inl x => (.inl (.inl x.1.1), .inl (.inr (baseRight p k x.1)))
  | .inr (.inl (π, t)) => (pathVertex p k π t, pathVertex p k π (t + 1))
  | .inr (.inr (d, true)) => (leaf p k d true, .inl (earlyEnd p k d))
  | .inr (.inr (d, false)) => (.inl (lateEnd p k d), leaf p k d false)

def network : Network where
  V := Vertex p k
  E := Edge p k
  S := Demand p k
  ends := edgeEnds p k
  cap := fun _ => 1
  src := fun d => leaf p k d true
  snk := fun d => leaf p k d false

end

end Construction

end B0126.LogRatio
