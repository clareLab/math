module

public import B0190.Pictures.DeletionOrders
public import B0190.Pictures.InverseTransitions
public import B0190.Pictures.CompositePaths

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open FiniteReadings

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {V : Type} {N : ℕ} {Δ Γ : Diagram P G a a} {i j : Fin Δ.cells}
  (e : DeletionSites Δ Γ i j) (p : ((x : α) × G x) → Equiv.Perm V)
  (u : Δ.EdgeValues (V × Fin N))

def Cancels (p : ((x : α) × G x) → Equiv.Perm V) (u : Δ.EdgeValues (V × Fin N))
    (i j : Fin Δ.cells) : Prop :=
  ∀ (k : Fin (P.input (Δ.rule i)).length) (l : Fin (P.output (Δ.rule j)).length),
    k.val = l.val → labelledInput p Δ i u k = Δ.outputValues j u l

def Compatible : Prop :=
  ∀ (s : Γ.Edge) (h : (Δ.edge (e.source s)).val.1 = some i),
    p (Γ.label s) (u (e.source s)).1 =
      p (Δ.label (e.exit s h)) (p (Δ.label (e.source s)) (u (e.source s)).1)

theorem exit_value (h : Cancels p u i j) (s : Γ.Edge)
    (hs : (Δ.edge (e.source s)).val.1 = some i) :
    u (e.exit s hs) = applyLabel p (Δ.label (e.source s)) (u (e.source s)) := by
  let k : Fin (P.input (Δ.rule i)).length := ⟨(Δ.edge (e.source s)).val.2, by
    have hh := (Δ.edge (e.source s)).property
    rw [hs] at hh
    exact hh⟩
  let l : Fin (P.output (Δ.rule j)).length := ⟨k, by rw [e.outer]; exact k.isLt⟩
  have hh := h k l rfl
  have hw : Δ.edge.symm ⟨(some i, k), k.isLt⟩ = e.source s :=
    Δ.edge.symm_apply_eq.mpr (Subtype.ext (Prod.ext hs.symm rfl))
  unfold labelledInput at hh
  rw [hw] at hh
  exact hh.symm

theorem target_value (h : Cancels p u i j) (hc : e.Compatible p u)
    (s : Γ.Edge) (t : Δ.Edge)
    (ht : (Δ.edge t).val = ((Γ.edge s).val.1.map e.cell, (Γ.edge s).val.2)) :
    applyLabel p (Δ.label t) (u t) = applyLabel p (Γ.label s) (u (e.source s)) := by
  obtain ⟨ha, hb⟩ := e.join s (e.source s) rfl
  by_cases hs : (Δ.edge (e.source s)).val.1 = some i
  · have he : t = e.exit s hs :=
      Δ.edge.injective (Subtype.ext (ht.trans (hb hs (e.exit s hs) rfl).1.symm))
    subst t
    rw [e.exit_value p u h s hs]
    exact Prod.ext (hc s hs).symm rfl
  · have he : t = e.source s := Δ.edge.injective (Subtype.ext (ht.trans (ha hs).1.symm))
    rw [he, (ha hs).2]

theorem input (h : Cancels p u i j) (hc : e.Compatible p u) (k : Fin Γ.cells)
    (v : Fin (P.input (Δ.rule (e.cell k))).length) (w : Fin (P.input (Γ.rule k)).length)
    (he : v.val = w.val) :
    labelledInput p Δ (e.cell k) u v = labelledInput p Γ k (u ∘ e.source) w := by
  apply e.target_value p u h hc (Γ.edge.symm ⟨(some k, w), w.isLt⟩)
    (Δ.edge.symm ⟨(some (e.cell k), v), v.isLt⟩)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Prod.ext rfl he

theorem output (k : Fin Γ.cells) (v : Fin (P.output (Δ.rule (e.cell k))).length)
    (w : Fin (P.output (Γ.rule k)).length) (he : v.val = w.val) :
    Δ.outputValues (e.cell k) u v = Γ.outputValues k (u ∘ e.source) w :=
  congrArg u (Subtype.ext (Prod.ext rfl he))

include e in
theorem inner_value (hp : ∀ x, p ⟨x, 1⟩ = 1)
    (k : Fin (P.output (Δ.rule i)).length) (l : Fin (P.input (Δ.rule j)).length)
    (he : k.val = l.val) :
    Δ.outputValues i u k = labelledInput p Δ j u l := by
  let s : Δ.Edge := ⟨(some i, k), k.isLt⟩
  obtain ⟨hw, hh⟩ := e.middle s rfl
  have ht : Δ.edge.symm ⟨(some j, l), l.isLt⟩ = s := by
    apply Δ.edge.symm_apply_eq.mpr
    apply Subtype.ext
    rw [hw]
    exact Prod.ext rfl he.symm
  have h₁ : p (Δ.label s) = 1 := by
    have h₂ : Δ.label s = ⟨(Δ.label s).1, 1⟩ := congrArg (Sigma.mk _) hh
    exact (congrArg p h₂).trans (hp _)
  unfold labelledInput
  dsimp only
  rw [ht, h₁]
  rfl

end

end B0190.Statements.Diagram.DeletionSites
