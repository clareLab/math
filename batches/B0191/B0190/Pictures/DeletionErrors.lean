module

public import B0190.Pictures.EdgeCoordinates
public import B0190.Pictures.CompositeEstimate

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open FiniteReadings B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {M N D : ℕ} {E : Finset (Diagram P G a a)} {L : Diagram P G a a}
  {ε : ℝ} {z : L.Edge → ℕ} {B : L.PermutationBlocks z (labelsOf E) ε}
  {A : RuleModel P B.Carrier N M} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {Δ Γ : E} {i j : Fin Δ.val.cells} (e : DeletionSites Δ.val Γ.val i j)
  (R : FiniteReadings E A B.labelPermutation hn D) {l k : List (Fin Γ.val.cells)}

def Defect (w : List (Fin Δ.val.cells)) (s : Γ.val.Edge) (x : Fin D) : Prop :=
  ∃ (h : (Δ.val.edge (e.source s)).val.1 = some i) (u : Δ.val.EdgeValues (B.Carrier × Fin N))
    (q : Auxiliary (factorDimension E B.Carrier N M)),
    (∀ a, (R.boundary.symm x).1.1 a = u (Δ.val.startEquiv a).val) ∧
    EvaluationPath (tables (A := A) (hn := hn) (p := B.labelPermutation) Δ) u w
      (R.boundary.symm x).1.2 q ∧
    B.labelPermutation (Γ.val.label s) (u (e.source s)).1 ≠
      B.labelPermutation (Δ.val.label (e.exit s h))
        (B.labelPermutation (Δ.val.label (e.source s)) (u (e.source s)).1)

theorem defect_bound {w : List (Fin Δ.val.cells)} (hw : Δ.val.CellOrder ∅ w)
    (hε : 0 ≤ ε) (s : Γ.val.Edge) :
    ((Finset.univ.filter (e.Defect R w s)).card : ℝ) ≤ ε * D := by
  by_cases hs : (Δ.val.edge (e.source s)).val.1 = some i
  · obtain ⟨T, r, f, hf⟩ := (R.cuts Δ).boundary_coordinate R.boundary hw (e.source s) hs
    let σ := B.labelPermutation (Γ.val.label s)
    let τ := B.labelPermutation (Δ.val.label (e.exit s hs)) *
      B.labelPermutation (Δ.val.label (e.source s))
    have hb : (hammingDist σ τ : ℝ) ≤ ε * Fintype.card B.Carrier := by
      obtain ⟨x, g, h, hg, hh, hm⟩ :=
        ((e.join s (e.source s) rfl).2 hs (e.exit s hs) rfl).2
      have h₁ := mem_labelsOf Δ.property (e.source s)
      have h₂ := mem_labelsOf Δ.property (e.exit s hs)
      rw [hg] at h₁
      rw [hh] at h₂
      have ht := B.label_error h₁ h₂
      rw [← hammingDist_mul_right (B.labelPermutation ⟨x, g⟩), inv_mul_cancel_right] at ht
      unfold σ τ
      rw [hg, hh, hm]
      exact ht
    have hc := card_coordinate_error f r σ τ ε hb
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hc
    intro x hx
    obtain ⟨_, u, q, hu, hp, he⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf u x q hu hp]; exact he⟩
  · have hh : Finset.univ.filter (e.Defect R w s) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs (Finset.mem_filter.mp hx).2.choose
    rw [hh, Finset.card_empty, Nat.cast_zero]
    positivity

theorem deletion_distance [NeZero N] [Nonempty B.Carrier]
    (hl : Δ.val.CellOrder ∅ (l.map e.cell ++ i :: j :: k.map e.cell))
    (hk : Γ.val.CellOrder ∅ (l ++ k)) (hε : 0 ≤ ε) :
    (hammingDist (R.evaluate Δ (l.map e.cell ++ i :: j :: k.map e.cell))
      (R.evaluate Γ (l ++ k)) : ℝ) ≤
      Δ.val.cells * (1 / (M + 1 : ℝ)) * D + Fintype.card Γ.val.Edge * (ε * D) := by
  let w := l.map e.cell ++ i :: j :: k.map e.cell
  let σ := R.evaluate Δ w
  let τ := R.evaluate Γ (l ++ k)
  let U := Finset.univ.filter fun x => ¬ R.Solution Δ w x (σ⁻¹ x)
  let W := Finset.univ.filter fun x => ∃ s, e.Defect R w s x
  have hp (x) : B.labelPermutation ⟨x, 1⟩ = 1 := by
    unfold PermutationBlocks.labelPermutation
    rw [(B.approximation x).2.1]
    rfl
  have hh : (Finset.univ.filter fun x => σ⁻¹ x ≠ τ⁻¹ x) ⊆ U ∪ W := by
    intro x hx
    by_contra he
    have hu : R.Solution Δ w x (σ⁻¹ x) := by
      by_contra h
      exact he (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨u, h₁, h₂, ht, hc⟩ := hu
    have ha : e.Compatible B.labelPermutation u := by
      intro s hs
      by_contra h
      exact he (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, s, hs, u, _, h₁, ht, h⟩))
    apply (Finset.mem_filter.mp hx).2
    exact (R.solution_eq Γ hk (solution (Δ := Δ) (Γ := Γ) (R := R)
      (l := l) (k := k) e hp h₁ h₂ ht hc ha)).symm
  have hb : (W.card : ℝ) ≤ Fintype.card Γ.val.Edge * (ε * D) :=
    card_exists_error (e.Defect R w) (ε * D) (e.defect_bound R hl hε)
  rw [hammingDist_inverse]
  have h₀ := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hh).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at h₀
  exact h₀.trans (add_le_add (R.solution_error Δ hl) hb)

end

end B0190.Statements.Diagram.DeletionSites
