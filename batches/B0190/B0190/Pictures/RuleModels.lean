module

public import B0190.Pictures.OrientedTables

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α I : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b : List α} {g : Geometry} {M N : ℕ} {V : Type} [Fintype V]

def ruleDimension (P : Presentation α) (V : Type) (N M : ℕ) (r : P.Name)
    (j : Fin (M + 1)) :=
  levelDimension (Nat.card (IndexedTuple V N (P.lhs r).length))
    (Nat.card (IndexedTuple V N (P.rhs r).length)) M j


theorem ruleDimension_pos [Nonempty V] [NeZero N] (r : P.Name) (j : Fin (M + 1)) :
    0 < ruleDimension P V N M r j :=
  levelDimension_pos Nat.card_pos Nat.card_pos M j

abbrev RuleModel (P : Presentation α) (V : Type) [Fintype V] (N M : ℕ) :=
  ∀ r : P.Name, LevelTable (IndexedTuple V N (P.lhs r).length)
    (IndexedTuple V N (P.rhs r).length) (ruleDimension P V N M r)

def orientedTable (A : RuleModel P V N M) (r : P.Name × Bool) :
    LevelTable (IndexedTuple V N (P.input r).length) (IndexedTuple V N (P.output r).length)
      (ruleDimension P V N M r.1) :=
  match r with
  | (s, true) => A s
  | (s, false) => (A s).symm

def cellModel (A : RuleModel P V N M) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (p : ((x : α) × G x) → Equiv.Perm V) (Δ : Diagram P G a b)
    (d : I → Fin (M + 1) → ℕ) (f : Fin Δ.cells → Fin N → I)
    (hf : ∀ i t, d (f i t) = ruleDimension P V N M (Δ.rule i).1) (i : Fin Δ.cells) :
    Δ.CellTable (V × Fin N) d N i :=
  (orientedTable A (Δ.rule i)).toCellTable (f i) (hf i)
    (labelledTuple N (List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).1)
      (fun j => p (Δ.label (Δ.edge.symm ⟨(some i, j), j.isLt⟩))))
    (tupleEquiv V N (List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).2))

namespace PermutationBlocks

variable {L : Diagram P G a a} {z : L.Edge → ℕ} {F : ∀ x, Finset (G x)} {ε : ℝ}
  (B : L.PermutationBlocks z F ε) [Inhabited L.EdgeColour]

def Prescribes (A : RuleModel P B.Carrier N M) : Prop :=
  ∀ r (i : L.Occurrence r) l,
    ((A r).right l).1.1 ∈ B.prescribedSet r false i ↔
      ((A r).left l).1.1 ∈ B.prescribedSet r true i

theorem exists_ruleModel [NeZero N]
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i) (M : ℕ) :
    ∃ A : RuleModel P B.Carrier N M, B.Prescribes A := by
  have aux (r : P.Name) := B.exists_uniform_table r (RemainingIndices N (P.lhs r).length)
    (RemainingIndices N (P.rhs r).length) hn h hz M
  choose e he using aux
  refine ⟨fun r => LevelTable.ofEquiv (d := ruleDimension P B.Carrier N M r) (e r), ?_⟩
  rintro r i ⟨j, p⟩
  exact (he r).1 j i p

variable {B} {A : RuleModel P B.Carrier N M}

theorem Prescribes.cell (h : B.Prescribes A) (i : Fin L.cells)
    (l : (orientedTable A (L.rule i)).domain) :
    let T := orientedTable A (L.rule i)
    (T.right l).1.1 ∈ rectangle B.block
      (row L.initialColours (some i) (P.output (L.rule i)).length) ↔
    (T.left l).1.1 ∈ rectangle B.block
      (row L.finalColours (some i) (P.input (L.rule i)).length) := by
  generalize he : L.rule i = r at l ⊢
  obtain ⟨r, _ | _⟩ := r
  · have hh := h r ⟨i, congrArg Prod.fst he⟩ l
    simp only [prescribedSet, sideRow, he, Bool.false_eq_true, ↓reduceIte] at hh
    exact hh.symm
  · have hh := h r ⟨i, congrArg Prod.fst he⟩ l
    simp only [prescribedSet, sideRow, he, Bool.true_eq_false, ↓reduceIte] at hh
    exact hh

end PermutationBlocks

end

end B0190.Statements.Diagram
