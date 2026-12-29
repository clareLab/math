module

public import B0190.Pictures.MatrixColumns

@[expose] public section

namespace B0190.Statements.Diagram.MatrixBlocks

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {E : Finset (Diagram P G a a)} {L : Diagram P G a a}
  {z : L.Edge → ℕ} {F : ∀ x, Finset (G x)} {ε : ℝ} {B : L.MatrixBlocks k z F ε}
  {M D N : ℕ} {A : RuleModel P B.Carrier N M}
  {p : ((x : α) × G x) → Equiv.Perm B.Carrier} (h : B.Matches p)
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (hl : L ∈ E)
  (R : FiniteReadings E A p hn D) [NeZero N] [Nonempty B.Carrier] [Inhabited L.EdgeColour]

private theorem separation_fraction {n m b f r v : ℕ}
    (hn : m * n = D) (hp : 0 < n) (hb : b * (M + 1) ≤ v * D)
    (hf : m ≤ f + b) (hr : f ≤ r) (hv : 2 * v * n ≤ M + 1) :
    1 / (2 * n : ℝ) * D ≤ (r : ℝ) := by
  have hh : 2 * (v * D) ≤ m * (M + 1) := by
    rw [← hn]
    convert Nat.mul_le_mul_right m hv using 1 <;> ring
  have ht : 2 * b ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M + 1 by omega)
    rw [mul_assoc]
    omega
  have he : D ≤ r * (2 * n) := by
    rw [← hn, ← mul_assoc, mul_comm r]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact_mod_cast he

include h in
theorem Matches.rank_bound (hr : IsReducedLoop g L)
    (ha : B.Prescribes A) {l : List (Fin L.cells)} (ht : L.CellOrder ∅ l)
    (hv : 2 * L.cells * boundaryDenominator L z ≤ M + 1) :
    1 / (2 * boundaryDenominator L z : ℝ) * D ≤
      matrixLength (R.matrixReading B.representation ⟨L, hl⟩ l) := by
  let Δ : E := ⟨L, hl⟩
  let C := R.cuts Δ
  let Q := R.matrixStep B.representation Δ
  let X := Finset.univ.filter (C.rectangleAt (B.edgeSet N) ∅)
  let Y := Finset.univ.filter fun x => C.rectangleAt (B.edgeSet N) ∅ x ∧
    ¬ C.IsFinalBasisColumn (B.edgeSet N) Q ∅ l x
  let s := C.start R.boundary
  let f := C.finish (fun u => Equiv.prodCongr (p (L.label u)) (Equiv.refl (Fin N))) R.boundary
  let Z := (X \ Y).image s
  have hcard : X.card * boundaryDenominator L z = D :=
    C.card_initial (R.common Δ) (B.edgeSet N) _ (B.initial_card N)
  have hy : Y.card * (M + 1) ≤ L.cells * D := h.loss hl R ha ht
  have hz : X.card ≤ Z.card + Y.card := by
    unfold Z
    rw [Finset.card_image_of_injective _ s.injective]
    exact (Finset.card_le_card (show X ⊆ X \ Y ∪ Y by
      intro x hx
      by_cases hh : x ∈ Y
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hh⟩))).trans
      (Finset.card_union_le _ _)
  have hp : 0 < boundaryDenominator L z := by
    have hw := edge_nonempty hn hr
    exact pow_pos (Nat.mul_pos (by decide) Fintype.card_pos) _
  unfold matrixLength
  rw [← rank_inverse_sub_one]
  refine separation_fraction hcard hp hy hz (rank_basis_columns _ Z ?_) hv
  intro x hx
  obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hr'
  have hs : C.IsFinalBasisColumn (B.edgeSet N) Q ∅ l r := by
    by_contra he
    exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h₁).2, he⟩)
  obtain ⟨y, hy', hc⟩ := hs
  refine ⟨f y, ?_, ?_⟩
  · intro hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    have hb := C.boundary_separation
      (fun w => Equiv.prodCongr (p (L.label w)) (Equiv.refl (Fin N))) R.boundary
      (B.edgeSet N) (h.boundary hn hr) y hy'
    apply hb
    change C.rectangleAt (B.edgeSet N) ∅ ((f⁻¹ * s)⁻¹ y)
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, ← he]
    rw [show s⁻¹ (s u) = u from s.symm_apply_apply _]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  · unfold FiniteReadings.matrixReading
    dsimp only
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, inv_inv, ← map_inv]
    have hi := isBasisColumn_perm (k := k) s⁻¹ (s r)
    rw [show s⁻¹ (s r) = r from s.symm_apply_apply _] at hi
    exact (isBasisColumn_perm f y).mul
      ((h.column hl R Finset.univ none y hy').mul (hc.mul hi))

end

end B0190.Statements.Diagram.MatrixBlocks
