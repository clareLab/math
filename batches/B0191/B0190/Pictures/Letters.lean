module

public import B0190.Pictures.Reachability

@[expose] public section

namespace B0190.Statements

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b : List α} {g : Geometry}

theorem Diagram.Readable.output_reachable {Δ : Diagram P G a b} (h : Δ.Readable g)
    (i : Fin Δ.cells) :
    ∃ c, ReachableWord P g a c ∧ ∀ x ∈ P.output (Δ.rule i), x ∈ c := by
  induction h with
  | permutation Δ σ h hσ =>
    have := i.isLt
    have hh := h.1
    omega
  | elementary Δ h =>
    obtain ⟨x, y, r, rfl, rfl, _, he, _⟩ := h
    refine ⟨x ++ P.output r ++ y, .step x y r (.refl _), ?_⟩
    rw [he]
    exact fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)
  | composite Δ₁ Δ₂ Δ h₁ _ h ih₁ ih₂ =>
    obtain ⟨e, he, he', _⟩ := h
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · rw [he]
      exact ih₁ j
    · rw [he']
      obtain ⟨c, hc, hmem⟩ := ih₂ j
      exact ⟨c, h₁.reachable.trans hc, hmem⟩

theorem Diagram.Readable.letter_reachable {Δ : Diagram P G a b} (h : Δ.Readable g)
    (s : Site (P.sourceWord a Δ.rule)) :
    ∃ c, ReachableWord P g a c ∧ s.letter ∈ c := by
  obtain ⟨⟨_ | i, n⟩, hn⟩ := s
  · exact ⟨a, .refl _, List.getElem_mem hn⟩
  · obtain ⟨c, hc, hmem⟩ := h.output_reachable i
    exact ⟨c, hc, hmem _ (List.getElem_mem hn)⟩

theorem Diagram.Readable.label_property {Δ : Diagram P G a b} (h : Δ.Readable g)
    (Q : α → Prop) (hQ : ∀ c x, ReachableWord P g a c → x ∈ c → Q x)
    (s : Site (P.sourceWord a Δ.rule)) : Q (Δ.label s).1 := by
  rw [Δ.letter_label]
  obtain ⟨c, hc, hx⟩ := h.letter_reachable s
  exact hQ c _ hc hx

end

end B0190.Statements
