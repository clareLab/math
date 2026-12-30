module

public import B0190.Pictures.Frontiers

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ Γ : Diagram P G a b}

structure Isomorphism (Δ Γ : Diagram P G a b) where
  cell : Fin Δ.cells ≃ Fin Γ.cells
  edge : Site (P.sourceWord a Δ.rule) ≃ Site (P.sourceWord a Γ.rule)
  rule : ∀ i, Γ.rule (cell i) = Δ.rule i
  source : ∀ s, (edge s).val = (s.val.1.map cell, s.val.2)
  target : ∀ s, (Γ.edge (edge s)).val = ((Δ.edge s).val.1.map cell, (Δ.edge s).val.2)
  label : ∀ s, Γ.label (edge s) = Δ.label s

theorem Isomorphic.nonempty (h : Δ.Isomorphic Γ) : Nonempty (Δ.Isomorphism Γ) := by
  obtain ⟨e, he, hw⟩ := h
  let f (s : Site (P.sourceWord a Δ.rule)) : Site (P.sourceWord a Γ.rule) :=
    ⟨(s.val.1.map e, s.val.2), by
      have hh : P.sourceWord a Γ.rule (s.val.1.map e) = P.sourceWord a Δ.rule s.val.1 := by
        cases s.val.1 with
        | none => rfl
        | some i => simp [Presentation.sourceWord, he]
      change s.val.2 < (P.sourceWord a Γ.rule (s.val.1.map e)).length
      rw [hh]
      exact s.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨_ | i, j⟩, h⟩ ⟨⟨_ | k, l⟩, h'⟩ h₁ <;>
        simp [f, Subtype.ext_iff] at h₁ ⊢ <;> exact h₁
    · rintro ⟨⟨_ | i, j⟩, h⟩
      · exact ⟨⟨(none, j), h⟩, rfl⟩
      · obtain ⟨k, rfl⟩ := e.surjective i
        change j < (P.output (Γ.rule (e k))).length at h
        rw [he] at h
        exact ⟨⟨(some k, j), h⟩, rfl⟩
  exact ⟨e, Equiv.ofBijective f hf, he, fun _ => rfl, fun s => (hw s (f s) rfl).1,
    fun s => (hw s (f s) rfl).2⟩

namespace Isomorphism

variable (e : Δ.Isomorphism Γ) {i : Fin Δ.cells} {S : Finset (Fin Δ.cells)}
  {l : List (Fin Δ.cells)}

theorem ready (h : Δ.Ready S i) : Γ.Ready (S.image e.cell) (e.cell i) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro t k hk hi
  obtain ⟨s, rfl⟩ := e.edge.surjective t
  rw [e.source] at hk
  rw [e.target] at hi
  cases hs : s.val.1 with
  | none => simp [hs] at hk
  | some j =>
    simp [hs] at hk
    subst k
    apply Finset.mem_image_of_mem
    apply h.2 s j hs
    cases ht : (Δ.edge s).val.1 <;> simp [ht] at hi ⊢
    exact hi

theorem order (h : Δ.CellOrder S l) : Γ.CellOrder (S.image e.cell) (l.map e.cell) := by
  induction h with
  | nil =>
    have hh : Finset.univ.image e.cell = Finset.univ := by
      ext k
      obtain ⟨i, rfl⟩ := e.cell.surjective k
      simp
    rw [hh]
    exact .nil
  | cons hi _ ih =>
    rw [Finset.image_insert] at ih
    exact .cons (e.ready hi) ih

theorem order_empty (h : Δ.CellOrder ∅ l) : Γ.CellOrder ∅ (l.map e.cell) := by
  simpa using e.order h

theorem input {j : Fin (P.input (Δ.rule i)).length}
    {k : Fin (P.input (Γ.rule (e.cell i))).length} (h : j.val = k.val) :
    e.edge (Δ.edge.symm ⟨(some i, j), j.isLt⟩) =
      Γ.edge.symm ⟨(some (e.cell i), k), k.isLt⟩ := by
  apply Γ.edge.injective
  apply Subtype.ext
  rw [e.target, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Prod.ext rfl h

theorem output {j : Fin (P.output (Δ.rule i)).length}
    {k : Fin (P.output (Γ.rule (e.cell i))).length} (h : j.val = k.val) :
    e.edge ⟨(some i, j), j.isLt⟩ = ⟨(some (e.cell i), k), k.isLt⟩ := by
  apply Subtype.ext
  rw [e.source]
  exact Prod.ext rfl h

theorem start (j : Fin a.length) : e.edge (Δ.startEquiv j).val = (Γ.startEquiv j).val := by
  apply Subtype.ext
  rw [e.source]
  rfl

theorem finish (j : Fin b.length) : e.edge (Δ.endEquiv j).val = (Γ.endEquiv j).val := by
  apply Γ.edge.injective
  apply Subtype.ext
  rw [e.target]
  simp [endEquiv]

end Isomorphism

end

end B0190.Statements.Diagram
