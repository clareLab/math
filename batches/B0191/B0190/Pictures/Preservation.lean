module

public import B0190.Pictures.RuleModels

@[expose] public section

namespace B0190.Statements.Diagram.PermutationBlocks

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} {B : L.PermutationBlocks z F ε}
  [Inhabited L.EdgeColour] {M D N : ℕ} {A : RuleModel P B.Carrier N M}
  (h : B.Prescribes A) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
  (d : I → Fin (M + 1) → ℕ) (f : Fin L.cells → Fin N → I)
  (hf : ∀ i t, d (f i t) = ruleDimension P B.Carrier N M (L.rule i).1)

include h in
theorem Prescribes.preserves (i : Fin L.cells) :
    (cellModel A hn B.labelPermutation L d f hf i).Preserves (B.edgeSet N) := by
  let T := orientedTable A (L.rule i)
  intro t l hx k
  change (T.right l).1.1 k ∈ B.block (⟨(some i, k), k.isLt⟩, false)
  rw [← initialColours_apply (L := L) (some i) k]
  suffices hh : (T.right l).1.1 ∈ rectangle B.block
      (row L.initialColours (some i) (P.output (L.rule i)).length) from hh k
  apply (h.cell i l).mpr
  intro j
  unfold row
  rw [finalColours_apply (L := L) (some i) j]
  let s := L.edge.symm ⟨(some i, j), j.isLt⟩
  let u := (T.left l).1.1 j
  have hp : (B.labelPermutation (L.label s)).symm u ∈ B.block (s, false) := hx j
  have he := (B.image s _).mpr hp
  change B.labelPermutation (L.label s) ((B.labelPermutation (L.label s)).symm u) ∈
    B.block (s, L.edgeSign s) at he
  rw [Equiv.apply_symm_apply] at he
  exact he

include h in
theorem Prescribes.separation [NeZero N] [Fintype I] [Nonempty B.Carrier]
    (hr : IsReducedLoop g L)
    (C : CutPermutations (cellModel A hn B.labelPermutation L d f hf) D)
    (e : Configurations d (Fin a.length → B.Carrier × Fin N) D ≃ Fin D)
    (hd : ∀ S, IsCommonMultiple (Assignments L (B.Carrier × Fin N) S) (LevelFibre d) D)
    {l : List (Fin L.cells)} (hl : L.CellOrder ∅ l)
    (hv : 2 * L.cells * boundaryDenominator L z ≤ M + 1) :
    (B0062.fixCount (C.reading (B.indexedPermutation N ∘ L.label) e l) : ℝ) ≤
      (1 - 1 / (2 * boundaryDenominator L z : ℝ)) * D :=
  B.separation hn hr C e hd (h.preserves hn d f hf) hl hv

end

end B0190.Statements.Diagram.PermutationBlocks
