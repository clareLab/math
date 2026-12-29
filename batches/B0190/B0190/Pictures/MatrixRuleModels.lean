module

public import B0190.Pictures.MatrixTables
public import B0190.Pictures.RuleModels

@[expose] public section

namespace B0190.Statements.Diagram.MatrixBlocks

noncomputable section

open scoped Classical

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} (B : L.MatrixBlocks k z F ε)
  {M N : ℕ}

def Matches (p : ((x : α) × G x) → Equiv.Perm B.Carrier) : Prop :=
  ∀ s j, p (L.label s) (B.index s false j) = B.index s (L.edgeSign s) j

theorem exists_matching : ∃ p, B.Matches p := by
  let W := (s : L.Edge) × Fin (B.count s)
  let f (u : W) := B.index u.1 false u.2
  let g (u : W) := B.index u.1 (L.edgeSign u.1) u.2
  have hi (b : L.Edge → Bool) : Function.Injective
      (fun u : W => B.index u.1 (b u.1) u.2) := by
    rintro ⟨s, i⟩ ⟨t, j⟩ he
    have hh : s = t := congrArg Prod.fst (B.disjoint s t _ _ i j he)
    subst t
    exact congrArg (Sigma.mk s) ((B.index s _).injective he)
  obtain ⟨e, he⟩ := exists_equiv_of_injective (Equiv.refl B.Carrier) f g
    (hi fun _ => false) (hi L.edgeSign)
  refine ⟨fun l => if l.2 = 1 then 1 else e, ?_⟩
  intro s j
  by_cases h : (L.label s).2 = 1
  · simp [edgeSign, h]
  · dsimp only
    rw [ite_eq_right h]
    exact he ⟨s, j⟩

def edgeSet (N : ℕ) (s : L.Edge) : Set (B.Carrier × Fin N) :=
  {x | x.1 ∈ B.block (s, false)}

def boundaryDenominator (L : Diagram P G a a) (z : L.Edge → ℕ) :=
  L.matrixBase ^ (∑ j : Fin a.length, z (L.startEquiv j).val)

theorem initial_card (N : ℕ) :
    (Finset.univ.filter fun x : Fin a.length → B.Carrier × Fin N =>
      ∀ j, x j ∈ B.edgeSet N (L.startEquiv j).val).card * boundaryDenominator L z =
      Fintype.card (Fin a.length → B.Carrier × Fin N) := by
  exact indexed_card (fun j => B.block ((L.startEquiv j).val, false)) _
    (rectangle_card B.block (fun t => z t.1) L.matrixBase B.block_card
      (fun j => ((L.startEquiv j).val, false)))

variable [Inhabited L.EdgeColour]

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

end

end B0190.Statements.Diagram.MatrixBlocks
