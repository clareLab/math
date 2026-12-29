module

public import B0190.Pictures.MatrixSeams
public import B0190.Pictures.CompositeEstimate

@[expose] public section

namespace B0190.Statements.Diagram

open B0187

noncomputable section

open scoped Classical
open FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] [DecidableEq V] {δ : ℝ}
  {Δ Γ Θ : Diagram P G a a} (ρ : ((x : α) × G x) → GL V k)

def LabelProducts (ρ : ((x : α) × G x) → GL V k) (δ : ℝ) (Δ Γ : Diagram P G a a) : Prop :=
  ∀ s t x (g h : G x), Δ.label s = ⟨x, g⟩ → Γ.label t = ⟨x, h⟩ →
    (((ρ ⟨x, g⟩ * ρ ⟨x, h⟩).val - (ρ ⟨x, g * h⟩).val).rank : ℝ) ≤ δ * Fintype.card V

theorem MatrixBlocks.labelProducts {L : Diagram P G a a} {z : L.Edge → ℕ}
    {E : Finset (Diagram P G a a)} (B : L.MatrixBlocks k z (labelsOf E) δ)
    (hΔ : Δ ∈ E) (hΓ : Γ ∈ E) : LabelProducts B.representation δ Δ Γ := by
  intro s t x g h hg hh
  have ha := mem_labelsOf hΔ s
  have hb := mem_labelsOf hΓ t
  rw [hg] at ha
  rw [hh] at hb
  rw [← neg_sub, rank_neg_real]
  exact (B.approximation x).2 g ha h hb

namespace CompositeSites

variable (e : CompositeSites Δ Γ Θ)

def FirstPart (s : Θ.Edge) (t : Δ.Edge) (X : GL V k) : Prop :=
  s = e.source (.inl t) ∧ X = 1

def SecondPart (s : Θ.Edge) (t : Γ.Edge) (X : GL V k) : Prop :=
  (∃ j, t = (Γ.startEquiv j).val ∧ s = e.source (.inl (Δ.endEquiv j).val) ∧
    X = ρ (Δ.label (Δ.endEquiv j).val)) ∨
  ∃ w, t = Site.cell w ∧ s = e.source (.inr w) ∧ X = 1

theorem first_matched :
    Matched (startMatch Θ Δ) 1 (e.FirstPart (V := V) (k := k)) := by
  intro w
  obtain ⟨j, rfl⟩ := Θ.startEquiv.surjective w
  rw [startMatch, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨Subtype.ext (e.upper (Δ.startEquiv j).val).symm, rfl⟩

theorem first_matches (hδ : 0 ≤ δ) (i : Fin Δ.cells) :
    MatchesCell e.FirstPart ρ δ (e.first i) i := by
  refine ⟨e.left i, ?_, ?_⟩
  · rintro _ t _ ⟨rfl, rfl⟩ ht
    have hh := (Δ.edge t).property
    rw [ht] at hh
    let j : CellSite (P.targetWord a Δ.rule) := ⟨i, (Δ.edge t).val.2, hh⟩
    have hj := e.internal t j (Subtype.ext (Prod.ext ht rfl))
    exact ⟨hj.1, LabelAgreement.of_eq ρ hδ hj.2⟩
  · intro s t hs ht
    refine ⟨Subtype.ext ?_, rfl⟩
    rw [hs, e.upper, ht]
    rfl

theorem second_matched {S : Finset (Fin Θ.cells)}
    {u : Θ.Frontier S ≃ Δ.Frontier Finset.univ} {b : Θ.Frontier S → GL V k}
    (h : Matched u b e.FirstPart) :
    Matched (u.trans (FiniteReadings.seam Δ Γ)) (Δ.incomingFamily ρ Finset.univ none ∘ u)
      (e.SecondPart ρ) := by
  intro s
  have hs := (h s).1
  obtain ⟨j, hj⟩ := Δ.endEquiv.surjective (u s)
  refine .inl ⟨j, ?_, by rw [hj, hs], ?_⟩
  · rw [Equiv.trans_apply, ← hj, FiniteReadings.seam, Equiv.trans_apply, Equiv.symm_apply_apply]
  · have hh : (Δ.edge (Δ.endEquiv j).val).val.1 = none := by simp [endEquiv]
    rw [Function.comp_apply, ← hj, incomingFamily, ite_eq_left hh]

theorem second_target {s : Θ.Edge} {t : Γ.Edge} {X : GL V k}
    (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Γ) (h : e.SecondPart ρ s t X) :
    (Θ.edge s).val = ((Γ.edge t).val.1.map e.second, (Γ.edge t).val.2) ∧
      LabelAgreement (Δ := Θ) (Γ := Γ) ρ δ s t X := by
  rcases h with ⟨j, rfl, rfl, rfl⟩ | ⟨w, rfl, rfl, rfl⟩
  · obtain ⟨he, x, g, h, hg, hh, hm⟩ :=
      e.seam (Δ.endEquiv j).val j (Equiv.apply_symm_apply _ _)
    refine ⟨he, ?_⟩
    change Γ.label (Γ.startEquiv j).val = _ at hh
    rw [LabelAgreement, hm, hg, hh]
    exact hp _ _ _ _ _ hg hh
  · exact ⟨(e.external w).1, LabelAgreement.of_eq ρ hδ (e.external w).2⟩

theorem second_matches (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Γ) (i : Fin Γ.cells) :
    MatchesCell (e.SecondPart ρ) ρ δ (e.second i) i := by
  refine ⟨e.right i, ?_, ?_⟩
  · intro s t X h ht
    obtain ⟨he, hh⟩ := e.second_target ρ hδ hp h
    rw [ht] at he
    exact ⟨he, hh⟩
  · intro s t hs ht
    have hh := t.property
    rw [ht] at hh
    let w : CellSite (P.sourceWord a Γ.rule) := ⟨i, t.val.2, hh⟩
    exact .inr ⟨w, Subtype.ext (Prod.ext ht rfl), Subtype.ext (hs.trans (e.lower w).symm), rfl⟩

theorem end_matches (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Γ) :
    MatchesEnd (e.SecondPart ρ) ρ δ := by
  intro s t X h ht
  obtain ⟨he, hh⟩ := e.second_target ρ hδ hp h
  rw [ht] at he
  exact ⟨he, hh⟩

end CompositeSites

end

end B0190.Statements.Diagram
