module

public import B0190.Pictures.MatrixDipoles

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} [Fintype V] [DecidableEq V]
  {Δ Γ : Diagram P G a a} {i j : Fin Δ.cells}
  (e : DeletionSites Δ Γ i j)
  (ρ : ((x : α) × G x) → GL V k) {δ : ℝ}

def Before (s : Γ.Edge) (t : Δ.Edge) (X : GL V k) : Prop :=
  t = e.source s ∧ X = 1

def After (s : Γ.Edge) (t : Δ.Edge) (X : GL V k) : Prop :=
  ((Δ.edge (e.source s)).val.1 ≠ some i ∧ t = e.source s ∧ X = 1) ∨
    ∃ h : (Δ.edge (e.source s)).val.1 = some i, t = e.exit s h ∧ X = ρ (Δ.label (e.source s))

theorem before_matched : Matched (startMatch Γ Δ) 1 (e.Before (V := V) (k := k)) := by
  intro w
  obtain ⟨t, rfl⟩ := Γ.startEquiv.surjective w
  rw [startMatch, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

theorem source_eq {s : Γ.Edge} {t : Δ.Edge} {u : Fin Γ.cells} (hs : s.val = (some u, t.val.2))
    (ht : t.val.1 = some (e.cell u)) : t = e.source s := by
  apply Subtype.ext
  change _ = (s.val.1.map e.cell, s.val.2)
  rw [hs]
  exact Prod.ext ht rfl

theorem target_eq {s : Γ.Edge} {t : Δ.Edge} {u : Fin Γ.cells}
    (hh : (Δ.edge t).val = ((Γ.edge s).val.1.map e.cell, (Γ.edge s).val.2))
    (ht : (Δ.edge t).val.1 = some (e.cell u)) :
    (Γ.edge s).val = (some u, (Δ.edge t).val.2) := by
  rw [hh] at ht ⊢
  obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp ht
  exact Prod.ext (hj.trans (congrArg some (e.injective he))) rfl

theorem before_cell (hδ : 0 ≤ δ) (u : Fin Γ.cells) :
    MatchesCell e.Before ρ δ u (e.cell u) := by
  refine ⟨(e.rule u).symm, ?_, ?_⟩
  · rintro s _ _ ⟨rfl, rfl⟩ ht
    have hh := (e.join s (e.source s) rfl).1
      (fun he => (e.excludes u).1 (Option.some.inj (ht.symm.trans he)))
    exact ⟨e.target_eq hh.1 ht, LabelAgreement.of_eq ρ hδ hh.2⟩
  · exact fun _ _ hs ht => ⟨e.source_eq hs ht, rfl⟩

theorem after_target (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Δ)
    {s : Γ.Edge} {t : Δ.Edge} {X : GL V k} (h : e.After ρ s t X) :
    (Δ.edge t).val = ((Γ.edge s).val.1.map e.cell, (Γ.edge s).val.2) ∧
      LabelAgreement (Δ := Γ) (Γ := Δ) ρ δ s t X := by
  rcases h with ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩
  · obtain ⟨hw, he⟩ := (e.join s (e.source s) rfl).1 hh
    exact ⟨hw, LabelAgreement.of_eq ρ hδ he⟩
  · obtain ⟨hw, x, g, h, hg, hh', he⟩ :=
      (e.join s (e.source s) rfl).2 hh (e.exit s hh) rfl
    refine ⟨hw, ?_⟩
    rw [LabelAgreement, he, hg, hh']
    exact hp _ _ _ _ _ hg hh'

theorem after_cell (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Δ) (u : Fin Γ.cells)
    (hu : ∀ t : Δ.Edge, t.val.1 = some (e.cell u) → (Δ.edge t).val.1 ≠ some i) :
    MatchesCell (e.After ρ) ρ δ u (e.cell u) := by
  refine ⟨(e.rule u).symm, ?_, ?_⟩
  · intro s t X h ht
    obtain ⟨hw, he⟩ := e.after_target ρ hδ hp h
    exact ⟨e.target_eq hw ht, he⟩
  · intro s t hs ht
    have hh := e.source_eq hs ht
    exact .inl ⟨by rw [← hh]; exact hu t ht, hh, rfl⟩

theorem after_end (hδ : 0 ≤ δ) (hp : LabelProducts ρ δ Δ Δ) :
    MatchesEnd (e.After ρ) ρ δ := by
  intro s t X h ht
  obtain ⟨hw, he⟩ := e.after_target ρ hδ hp h
  rw [hw] at ht ⊢
  refine ⟨Prod.ext ?_ rfl, he⟩
  cases h : (Γ.edge s).val.1 <;> simp [h] at ht ⊢

theorem after_matched {S T U : Finset (Fin Δ.cells)} {W : Finset (Fin Γ.cells)}
    (h : Δ.CutStep S i T) (g : Δ.CutStep T j U)
    {r : Γ.Frontier W ≃ Δ.Frontier S} {b : Γ.Frontier W → GL V k}
    (hm : Matched r b e.Before) :
    Matched (r.trans (e.reconnect h g)) (Δ.incomingFamily ρ S (some i) ∘ r) (e.After ρ) := by
  intro s
  have he := (hm s).1
  by_cases hs : (Δ.edge (r s).val).val.1 = some i
  · have hh := hs
    rw [he] at hh
    refine .inr ⟨hh, ?_, ?_⟩
    · apply Subtype.ext
      rw [Equiv.trans_apply, e.reconnect_of_eq h g _ hs, he]
      rfl
    · rw [Function.comp_apply, incomingFamily, ite_eq_left hs, he]
  · refine .inl ⟨by rwa [← he], ?_, ?_⟩
    · rw [Equiv.trans_apply, e.reconnect_of_ne h g _ hs, he]
    · rw [Function.comp_apply, incomingFamily, ite_eq_right hs]

end

end B0190.Statements.Diagram.DeletionSites
