module

public import B0190.Pictures.MatrixRuleModels
public import B0190.Pictures.SeparatingReadings

@[expose] public section

namespace B0190.Statements.Diagram.MatrixBlocks

noncomputable section

open scoped Classical
open CutStep

variable {α I k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} {B : L.MatrixBlocks k z F ε}
  [Inhabited L.EdgeColour] {M D N : ℕ} {A : RuleModel P B.Carrier N M}
  {p : ((x : α) × G x) → Equiv.Perm B.Carrier} (h : B.Matches p)

omit [Inhabited L.EdgeColour] in
include h in
theorem Matches.mem (s : L.Edge) (v : B.Carrier) (hv : v ∈ B.block (s, false)) :
    p (L.label s) v ∈ B.block (s, L.edgeSign s) := by
  obtain ⟨j, rfl⟩ := hv
  exact ⟨j, (h s j).symm⟩

include h in
theorem Matches.preserves (ha : B.Prescribes A) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (d : I → Fin (M + 1) → ℕ) (f : Fin L.cells → Fin N → I)
    (hf : ∀ i t, d (f i t) = ruleDimension P B.Carrier N M (L.rule i).1) (i : Fin L.cells) :
    (cellModel A hn p L d f hf i).Preserves (B.edgeSet N) := by
  let T := orientedTable A (L.rule i)
  intro t l hx k
  change (T.right l).1.1 k ∈ B.block (⟨(some i, k), k.isLt⟩, false)
  rw [← PermutationBlocks.initialColours_apply (L := L) (some i) k]
  suffices hh : (T.right l).1.1 ∈ rectangle B.block
      (row L.initialColours (some i) (P.output (L.rule i)).length) from hh k
  apply (ha.cell i l).mpr
  intro j
  unfold row
  rw [PermutationBlocks.finalColours_apply (L := L) (some i) j]
  let s := L.edge.symm ⟨(some i, j), j.isLt⟩
  let u := (T.left l).1.1 j
  have he := h.mem s ((p (L.label s)).symm u) (hx j)
  rw [Equiv.apply_symm_apply] at he
  exact he

include h in
theorem Matches.boundary (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hr : IsReducedLoop g L) (x : Fin a.length → B.Carrier × Fin N)
    (hx : ∀ j, x j ∈ B.edgeSet N (L.endEquiv j).val) :
    ¬ ∀ j, (Equiv.prodCongr (p (L.label (L.endEquiv j).val)) (Equiv.refl (Fin N))) (x j) ∈
      B.edgeSet N (L.startEquiv j).val := by
  intro he
  let y (j : Fin a.length) := p (L.label (L.endEquiv j).val) (x j).1
  refine Set.disjoint_left.mp (B.boundary_disjoint hn hr)
    (show y ∈ B.boundarySet L.initialColours from ?_) ?_
  · intro j
    unfold row
    rw [PermutationBlocks.initialColours_apply (L := L) none j]
    exact he j
  · intro j
    unfold row
    rw [PermutationBlocks.finalColours_apply (L := L) none j]
    exact h.mem (L.endEquiv j).val (x j).1 (hx j)

end

end B0190.Statements.Diagram.MatrixBlocks
