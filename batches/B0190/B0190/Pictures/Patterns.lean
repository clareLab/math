module

public import B0190.Pictures.Deletion
public import B0190.Pictures.FiniteTests

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable (Δ : Diagram P G a b)

abbrev EdgeColour := Site (P.sourceWord a Δ.rule) × Bool

def initialPattern (o : Option (Fin Δ.cells)) : Set (ℕ × Δ.EdgeColour) :=
  {z | z.2.1.val = (o, z.1) ∧ z.2.2 = false}

def terminalPattern (o : Option (Fin Δ.cells)) : Set (ℕ × Δ.EdgeColour) :=
  {z | (Δ.edge z.2.1).val = (o, z.1) ∧ (z.2.2 = false ↔ (Δ.label z.2.1).2 = 1)}

omit [∀ x, Group (G x)] in
theorem initialPattern_injective (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    Function.Injective (fun c => Δ.initialPattern (some c)) := by
  intro i j h
  let s : Site (P.sourceWord a Δ.rule) :=
    ⟨(some i, 0), List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).2⟩
  have hh : (0, s, false) ∈ Δ.initialPattern (some j) := by
    change Δ.initialPattern (some i) = Δ.initialPattern (some j) at h
    rw [← h]
    exact ⟨rfl, rfl⟩
  exact Option.some.inj (congrArg Prod.fst hh.1)

theorem terminalPattern_injective (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    Function.Injective (fun c => Δ.terminalPattern (some c)) := by
  intro i j h
  let t : Site (P.targetWord b Δ.rule) :=
    ⟨(some i, 0), List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).1⟩
  obtain ⟨s, hs⟩ := Δ.edge.surjective t
  obtain ⟨z, hz⟩ : ∃ z : Bool, (z = false ↔ (Δ.label s).2 = 1) := by
    by_cases h : (Δ.label s).2 = 1
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  have hh : (0, s, z) ∈ Δ.terminalPattern (some j) := by
    change Δ.terminalPattern (some i) = Δ.terminalPattern (some j) at h
    rw [← h]
    exact ⟨congrArg Subtype.val hs, hz⟩
  have he : (Δ.edge s).val = (some j, 0) := hh.1
  rw [hs] at he
  exact Option.some.inj (congrArg Prod.fst he)

theorem isDipole_of_pattern {i j : Fin Δ.cells}
    (hr : Δ.rule j = ((Δ.rule i).1, !(Δ.rule i).2))
    (h : Δ.initialPattern (some i) ⊆ Δ.terminalPattern (some j)) : Δ.IsDipole i j := by
  refine ⟨hr, ?_⟩
  intro s hs
  have he := h (show (s.val.2, s, false) ∈ Δ.initialPattern (some i) from
    ⟨Prod.ext hs rfl, rfl⟩)
  exact ⟨he.1, he.2.mp rfl⟩

theorem boundary_pattern {L : Diagram P G a a}
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : L.initialPattern none ⊆ L.terminalPattern none) :
    (PresentedGroup.of L : DiagramGroup P G a) = 1 := by
  have hs (s : Site (P.sourceWord a L.rule)) (he : s.val.1 = none) :
      (L.edge s).val = (none, s.val.2) ∧ (L.label s).2 = 1 := by
    have hh := h (show (s.val.2, s, false) ∈ L.initialPattern none from
      ⟨Prod.ext he rfl, rfl⟩)
    exact ⟨hh.1, hh.2.mp rfl⟩
  have hc : L.cells = 0 := by
    by_contra! hne
    obtain ⟨s, he, ht⟩ := exists_top_edge hn L (Nat.pos_of_ne_zero hne)
    exact ht (congrArg Prod.fst (hs s he).1)
  have he : L.Isomorphic (identity P G a) := by
    let e : Fin L.cells ≃ Fin (identity P G a).cells := finCongr hc
    refine ⟨e, fun i => Fin.elim0 (e i), ?_⟩
    intro s t ht
    rcases s.cases_boundary_cell with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h' : t = Site.boundary (P.sourceWord a (identity P G a).rule) i :=
        Subtype.ext ht
      subst t
      obtain ⟨hw, hl⟩ := hs (Site.boundary _ i) rfl
      constructor
      · rw [hw]
        rfl
      · have hk := L.letter_label (Site.boundary _ i)
        change (⟨(Site.boundary (P.sourceWord a L.rule) i).letter, 1⟩ :
          (z : α) × G z) = L.label _
        rw [← hk, ← hl]
    · exact Fin.elim0 (e i.1)
  exact (of_eq_of_relation (.inl he)).trans of_identity

theorem pattern_separation {L : Diagram P G a a} {g : Geometry}
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L) :
    ¬ L.initialPattern none ⊆ L.terminalPattern none ∧
    ∀ i j, L.rule j = ((L.rule i).1, !(L.rule i).2) →
      ¬ L.initialPattern (some i) ⊆ L.terminalPattern (some j) := by
  refine ⟨fun he => h.2.1 (boundary_pattern hn he), ?_⟩
  intro i j hr he
  obtain ⟨Γ, hΓ⟩ := (L.isDipole_of_pattern hr he).exists_deletion hn
  exact h.2.2 Γ hΓ

end Diagram

end

end B0190.Statements
