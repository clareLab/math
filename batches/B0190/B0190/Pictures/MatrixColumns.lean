module

public import B0190.Pictures.MatrixReadings
public import B0190.Pictures.MatrixEdgeSets

@[expose] public section

namespace B0190.Statements.Diagram.MatrixBlocks

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {E : Finset (Diagram P G a a)} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} {B : L.MatrixBlocks k z F ε}
  {M D N : ℕ} {A : RuleModel P B.Carrier N M}
  {p : ((x : α) × G x) → Equiv.Perm B.Carrier} (h : B.Matches p)
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (hl : L ∈ E)
  (R : FiniteReadings E A p hn D)

def representation (B : L.MatrixBlocks k z F ε) (l : (x : α) × G x) :=
  B.model l.1 l.2

include h in
theorem Matches.column (S : Finset (Fin L.cells)) (o : Option (Fin L.cells))
    (x : Fin D) (hx : (R.cuts ⟨L, hl⟩).rectangleAt (B.edgeSet N) S x) :
    IsBasisColumn (R.edgeCorrection B.representation ⟨L, hl⟩ S o) x x := by
  apply edgeRepresentation_column
  intro w v
  obtain ⟨j, hj⟩ := hx w
  dsimp only
  split
  · apply correction_column
    intro y
    rw [← hj, h w.val j]
    exact B.column w.val j y
  · rw [Units.val_one, Matrix.one_apply]

include h in
theorem Matches.step (S : Finset (Fin L.cells)) (i : Fin L.cells)
    (x : Fin D) (hx : (R.cuts ⟨L, hl⟩).rectangleAt (B.edgeSet N) S x) :
    IsBasisColumn (R.matrixStep B.representation ⟨L, hl⟩ S i)⁻¹ x
      (((R.cuts ⟨L, hl⟩).perm S i)⁻¹ x) := by
  rw [FiniteReadings.matrixStep, mul_inv_rev, inv_inv, ← map_inv]
  exact (isBasisColumn_perm _ x).mul (h.column hl R S (some i) x hx)

include h in
theorem Matches.loss [NeZero N] [Nonempty B.Carrier] [Inhabited L.EdgeColour]
    (ha : B.Prescribes A) {l : List (Fin L.cells)} (ht : L.CellOrder ∅ l) :
    let C := R.cuts ⟨L, hl⟩
    (Finset.univ.filter fun x => C.rectangleAt (B.edgeSet N) ∅ x ∧
      ¬ C.IsFinalBasisColumn (B.edgeSet N) (R.matrixStep B.representation ⟨L, hl⟩) ∅ l x).card *
      (M + 1) ≤ L.cells * D := by
  let Δ : E := ⟨L, hl⟩
  have he := h.preserves ha hn (factorDimension E B.Carrier N M) (factorIndex E Δ)
    (fun _ _ => rfl)
  have hc := (R.cuts Δ).card_not_isFinalBasisColumn (B.edgeSet N) (R.matrixStep B.representation Δ)
    (R.common Δ) he (fun S i _ _ => h.step hl R S i) L.isCut_empty ht
  rwa [show l.length = L.cells by simpa using ht.length] at hc

end

end B0190.Statements.Diagram.MatrixBlocks
