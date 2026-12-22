module

public import B0053.Encoding.Base.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace B0053

variable {t N : ℕ}

abbrev Block (t N : ℕ) := List (List (BaseVar t N × Bool))

noncomputable def flagZeroRows (G : CycleUnion N) (τ : Table t N) : List (FlowVar t N → ℕ) :=
  (rowList G τ).filter fun σ => σ (.flag τ.1.castSucc τ.2.2) = 0

noncomputable def selectorBlocks (G : CycleUnion N) (τ : Table t N) : List (Block t N) :=
  (flagZeroRows G τ).flatMap fun σ =>
    [[(.select τ σ, false), (.flag τ.1.castSucc τ.2.2, false)]] ::
      if τ.1.val = 0 then [[[(.select τ σ, false)]]] else []

noncomputable def tableBlocks (G : CycleUnion N) (τ : Table t N) : List (Block t N) :=
  (tableConstraints G τ).map Constraint.clauses ++ selectorBlocks G τ

def edgeBlock (i : Fin t) (j : Fin N) (e : Fin (2 * N)) : Block t N :=
  (edgeConstraints i j e).flatMap Constraint.clauses

noncomputable def blocks (t : ℕ) (G : CycleUnion N) : List (Block t N) :=
  (unitConstraints t G).map Constraint.clauses ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange (2 * N)).map fun e => edgeBlock i j e) ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange N).flatMap fun v => tableBlocks G (i, j, v))

noncomputable def blockVars (K : Block t N) : Finset (BaseVar t N) := by
  classical
  exact (K.flatten.map Prod.fst).toFinset

noncomputable def block (t : ℕ) (G : CycleUnion N) (q : Fin (blocks t G).length) : Block t N :=
  (blocks t G).get q

abbrev Copy (t : ℕ) (G : CycleUnion N) :=
  Σ q : Fin (blocks t G).length, {c // c ∈ blockVars (block t G q)}

noncomputable def allVars (t : ℕ) (G : CycleUnion N) : Finset (BaseVar t N) := by
  classical
  exact Finset.univ.biUnion fun q => blockVars (block t G q)

abbrev UsedVar (t : ℕ) (G : CycleUnion N) := {c // c ∈ allVars t G}

abbrev Var (t : ℕ) (G : CycleUnion N) := Copy t G ⊕ Copy t G ⊕ UsedVar t G

def Var.base {G : CycleUnion N} : Var t G → BaseVar t N
  | .inl x => x.2.1
  | .inr (.inl x) => x.2.1
  | .inr (.inr c) => c.1

theorem mem_allVars {G : CycleUnion N} (x : Copy t G) : x.2.1 ∈ allVars t G := by
  classical
  unfold allVars
  exact Finset.mem_biUnion.2 ⟨x.1, Finset.mem_univ _, x.2.2⟩

noncomputable def before {G : CycleUnion N} (x : Copy t G) : Finset (Fin (blocks t G).length) := by
  classical
  exact Finset.univ.filter fun q => q < x.1 ∧ x.2.1 ∈ blockVars (block t G q)

theorem mem_before {G : CycleUnion N} {x : Copy t G} {q : Fin (blocks t G).length} :
    q ∈ before x ↔ q < x.1 ∧ x.2.1 ∈ blockVars (block t G q) := by
  classical
  unfold before
  simp

noncomputable def previous {G : CycleUnion N} (x : Copy t G) : Var t G :=
  if h : (before x).Nonempty then
    .inr (.inl ⟨(before x).max' h, x.2.1, (mem_before.1 ((before x).max'_mem h)).2⟩)
  else .inr (.inr ⟨x.2.1, mem_allVars x⟩)

noncomputable def copyLiteral {G : CycleUnion N} (q : Fin (blocks t G).length)
    (l : BaseVar t N × Bool) : Option (Var t G × Bool) := by
  classical
  exact if h : l.1 ∈ blockVars (block t G q) then some (.inl ⟨q, l.1, h⟩, l.2) else none

noncomputable def blockClauses (t : ℕ) (G : CycleUnion N) : List (List (Var t G × Bool)) :=
  (List.finRange (blocks t G).length).flatMap fun q =>
    (block t G q).map fun cl => cl.filterMap (copyLiteral q)

noncomputable def equivalenceClauses {G : CycleUnion N} (x : Copy t G) :
    List (List (Var t G × Bool)) :=
  [[(previous x, false), (.inl x, true)], [(.inl x, false), (.inr (.inl x), true)],
    [(.inr (.inl x), false), (previous x, true)]]

noncomputable def connectorClauses (t : ℕ) (G : CycleUnion N) : List (List (Var t G × Bool)) :=
  (Finset.univ : Finset (Copy t G)).toList.flatMap equivalenceClauses

noncomputable def numVars (t : ℕ) (G : CycleUnion N) : ℕ :=
  Fintype.card (Var t G)

noncomputable def varIndex (t : ℕ) (G : CycleUnion N) : Var t G ≃ Fin (numVars t G) :=
  Fintype.equivFin (Var t G)

noncomputable def formula (t : ℕ) (G : CycleUnion N) : CNF (numVars t G) :=
  (blockClauses t G ++ connectorClauses t G).map fun cl => cl.map fun l => (varIndex t G l.1, l.2)

noncomputable def lift (G : CycleUnion N) (a : FlowAssignment t N) :
    Fin (numVars t G) → Bool :=
  fun x => baseValue G a ((varIndex t G).symm x).base

noncomputable def dep (G : CycleUnion N) (x : Fin (numVars t G)) : Finset (FlowVar t N) :=
  baseDep G ((varIndex t G).symm x).base

end B0053
