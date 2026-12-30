module

public import B0190.Pictures.Reconnection

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

namespace Removal

variable {Δ : Diagram P G a b} {i j : Fin Δ.cells} (D : Removal Δ i j)

theorem letter_source (s : Site (P.sourceWord a D.rule)) : (D.source s).letter = s.letter :=
  Site.letter_map _ D.sourceWord s

theorem letter_exitSite (s : Site (P.sourceWord a D.rule)) :
    (D.exitSite s).letter = (D.source s).letter := by
  by_cases h : (Δ.edge (D.source s)).val.1 = some i
  · rw [← Δ.letter_edge (D.source s)]
    simp only [Site.letter, D.exitSite_of_eq s h, h, Presentation.sourceWord,
      Presentation.targetWord, D.outer]
  · rw [D.exitSite_of_ne _ h]

theorem letter_edge (s : Site (P.sourceWord a D.rule)) : (D.edge s).letter = s.letter := by
  have he : (D.target (D.edge s)).letter = (D.edge s).letter :=
    Site.letter_map _ D.targetWord _
  rw [← he, D.target_edge, Δ.letter_edge, D.letter_exitSite, D.letter_source]

def label (s : Site (P.sourceWord a D.rule)) : (x : α) × G x :=
  if (Δ.edge (D.source s)).val.1 = some i then
    Gluing.product (Δ.label (D.source s)) (Δ.label (D.exitSite s))
  else Δ.label (D.source s)

theorem letter_label (s : Site (P.sourceWord a D.rule)) : (D.label s).1 = s.letter := by
  unfold label
  split <;> exact (Δ.letter_label _).trans (D.letter_source s)

theorem acyclic (s : Site (P.sourceWord a D.rule)) (k l : Fin D.cells)
    (hk : s.val.1 = some k) (hl : (D.edge s).val.1 = some l) :
    D.height (D.e k) < D.height (D.e l) := by
  have hs : (D.source s).val.1 = some (D.e k) := congrArg (Option.map D.e) hk
  have ht : (Δ.edge (D.exitSite s)).val.1 = some (D.e l) := by
    rw [← D.target_edge]
    exact congrArg (Option.map D.e) hl
  by_cases h : (Δ.edge (D.source s)).val.1 = some i
  · exact (D.increasing _ _ _ hs h).trans (D.lt.trans (D.increasing _ _ _
      (congrArg Prod.fst (D.exitSite_of_eq _ h)) ht))
  · rw [D.exitSite_of_ne _ h] at ht
    exact D.increasing _ _ _ hs ht

def deletion : Diagram P G a b where
  cells := D.cells
  rule := D.rule
  edge := D.edge
  label := D.label
  letter_edge := D.letter_edge
  letter_label := D.letter_label
  acyclic := ⟨D.height ∘ D.e, D.acyclic⟩

theorem isDipoleDeletion : Δ.IsDipoleDeletion D.deletion := by
  refine ⟨i, j, D.e, D.dipole.inverse, D.dipole.middle, D.injective, D.range, fun _ => rfl, ?_⟩
  intro s t ht
  have he : t = D.source s := Subtype.ext ht
  subst t
  have hw := congrArg Subtype.val (D.target_edge s).symm
  constructor
  · intro h
    rw [D.exitSite_of_ne _ h] at hw
    exact ⟨hw, show D.label s = _ from by simp [label, h]⟩
  · intro h p hp
    have he : p = D.exitSite s := Subtype.ext (hp.trans (D.exitSite_of_eq _ h).symm)
    subst p
    refine ⟨hw, ?_⟩
    change ∃ (x : α) (g h : G x), Δ.label (D.source s) = ⟨x, g⟩ ∧
      Δ.label (D.exitSite s) = ⟨x, h⟩ ∧ D.label s = ⟨x, g * h⟩
    unfold label
    erw [ite_eq_left h]
    apply Gluing.product_eq
    rw [Δ.letter_label, Δ.letter_label]
    exact D.letter_exitSite s

end Removal

theorem IsDipole.exists_deletion {Δ : Diagram P G a b} {i j : Fin Δ.cells}
    (h : Δ.IsDipole i j) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    ∃ Γ, Δ.IsDipoleDeletion Γ := by
  obtain ⟨D⟩ := h.exists_removal hn
  exact ⟨D.deletion, D.isDipoleDeletion⟩

theorem exists_reduced (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    {g : Geometry} (x : pictureProduct P G g a) :
    ∃ Δ : Diagram P G a a, Δ.Supported g ∧ x.val = PresentedGroup.of Δ ∧
      ∀ i j, ¬ Δ.IsDipole i j := by
  obtain ⟨Δ, hΔ, he, hm⟩ := exists_minimal hn x
  refine ⟨Δ, hΔ, he, ?_⟩
  intro i j h
  obtain ⟨Γ, hΓ⟩ := h.exists_deletion hn
  exact hm Γ hΓ

end Diagram

end

end B0190.Statements
