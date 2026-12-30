module

public import B0190.Pictures.IndexedTuples

@[expose] public section

namespace B0190.Statements.Diagram.PermutationBlocks

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} (B : L.PermutationBlocks z F ε)
  {M D N : ℕ} {d : I → Fin (M + 1) → ℕ}

def labelPermutation (s : (x : α) × G x) : Equiv.Perm B.Carrier :=
  Equiv.prodCongr (Equiv.refl _) (B.perm s.1 s.2).symm

def indexedPermutation (N : ℕ) (s : (x : α) × G x) : Equiv.Perm (B.Carrier × Fin N) :=
  Equiv.prodCongr (B.labelPermutation s) (Equiv.refl _)

def edgeSet (N : ℕ) (s : L.Edge) : Set (B.Carrier × Fin N) :=
  {x | x.1 ∈ B.block (s, false)}

def boundaryDenominator (L : Diagram P G a a) (z : L.Edge → ℕ) :=
  L.blockBase ^ (∑ j : Fin a.length, z (L.startEquiv j).val)

theorem boundaryDenominator_pos (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : IsReducedLoop g L) : 0 < boundaryDenominator L z := by
  have hw := edge_nonempty hn h
  exact pow_pos (Nat.mul_pos (by decide) Fintype.card_pos) _

variable [Inhabited L.EdgeColour]

omit [∀ x, Group (G x)] in
theorem initialColours_apply (o : Option (Fin L.cells)) (j : Fin (P.sourceWord a L.rule o).length) :
    L.initialColours o j = (⟨(o, j), j.isLt⟩, false) :=
  extendSites_apply (fun s : L.Edge => (s, false)) ⟨(o, j), j.isLt⟩

theorem finalColours_apply (o : Option (Fin L.cells)) (j : Fin (P.targetWord a L.rule o).length) :
    let s := L.edge.symm ⟨(o, j), j.isLt⟩
    L.finalColours o j = (s, L.edgeSign s) :=
  extendSites_apply ((fun s : L.Edge => (s, L.edgeSign s)) ∘ L.edge.symm) ⟨(o, j), j.isLt⟩

omit [Inhabited L.EdgeColour] in
theorem indexed_initial_card (N : ℕ) :
    (Finset.univ.filter fun x : Fin a.length → B.Carrier × Fin N =>
      ∀ j, x j ∈ B.edgeSet N (L.startEquiv j).val).card * boundaryDenominator L z =
      Fintype.card (Fin a.length → B.Carrier × Fin N) := by
  exact indexed_card (fun j => B.block ((L.startEquiv j).val, false)) _
    (rectangle_card B.block (fun t => z t.1) L.blockBase B.card
      (fun j => ((L.startEquiv j).val, false)))

theorem indexed_boundary_disjoint (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : IsReducedLoop g L) (x : Fin a.length → B.Carrier × Fin N)
    (hx : ∀ j, x j ∈ B.edgeSet N (L.endEquiv j).val) :
    ¬ ∀ j, B.indexedPermutation N (L.label (L.endEquiv j).val) (x j) ∈
      B.edgeSet N (L.startEquiv j).val := by
  intro he
  let y (j : Fin a.length) := B.labelPermutation (L.label (L.endEquiv j).val) (x j).1
  refine Set.disjoint_left.mp (B.boundary_disjoint hn h)
    (show y ∈ B.boundarySet L.initialColours from ?_) ?_
  · intro j
    unfold row
    rw [initialColours_apply (L := L) none j]
    exact he j
  · intro j
    unfold row
    rw [finalColours_apply (L := L) none j]
    exact (B.image (L.endEquiv j).val (x j).1).mpr (hx j)

theorem separation [Fintype I] [NeZero N] [Nonempty B.Carrier]
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    {A : ∀ i, L.CellTable (B.Carrier × Fin N) d N i} (C : CutPermutations A D)
    (e : Configurations d (Fin a.length → B.Carrier × Fin N) D ≃ Fin D)
    (hd : ∀ S, IsCommonMultiple (Assignments L (B.Carrier × Fin N) S) (LevelFibre d) D)
    (ha : ∀ i, (A i).Preserves (B.edgeSet N)) {l : List (Fin L.cells)} (hl : L.CellOrder ∅ l)
    (hv : 2 * L.cells * boundaryDenominator L z ≤ M + 1) :
    (B0062.fixCount (C.reading (B.indexedPermutation N ∘ L.label) e l) : ℝ) ≤
      (1 - 1 / (2 * boundaryDenominator L z : ℝ)) * D :=
  C.separation _ e (B.edgeSet N) hd ha hl _ (boundaryDenominator_pos hn h)
    (B.indexed_initial_card N) (B.indexed_boundary_disjoint hn h) hv

end

end B0190.Statements.Diagram.PermutationBlocks
