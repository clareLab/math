module

public import B0190.Pictures.DiagramIsomorphisms
public import B0190.Pictures.Transitions

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

namespace FiniteReadings

variable (R : FiniteReadings E A p hn D)

abbrev tables {A : RuleModel P V N M} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
    {p : ((x : α) × G x) → Equiv.Perm V} (Δ : E) :=
  cellModel A hn p Δ.val (factorDimension E V N M) (factorIndex E Δ) (fun _ _ => rfl)

abbrev Solution (Δ : E) (l : List (Fin Δ.val.cells)) (x y : Fin D) :=
  BoundaryValues (tables (A := A) (hn := hn) (p := p) Δ)
    (fun s => Equiv.prodCongr (p (Δ.val.label s)) (Equiv.refl (Fin N))) R.boundary l x y

theorem solution_eq (Δ : E) {l : List (Fin Δ.val.cells)} (hl : Δ.val.CellOrder ∅ l)
    {x y : Fin D} (h : R.Solution Δ l x y) : (R.evaluate Δ l)⁻¹ x = y :=
  (R.cuts Δ).reading_eq _ R.boundary hl h

theorem card_no_solution [Nonempty V] [NeZero N] (Δ : E) {l : List (Fin Δ.val.cells)}
    (hl : Δ.val.CellOrder ∅ l) :
    (Finset.univ.filter fun x => ¬ R.Solution Δ l x ((R.evaluate Δ l)⁻¹ x)).card *
      (M + 1) ≤ Δ.val.cells * D :=
  (R.cuts Δ).card_no_boundaryValues _ R.boundary (R.common Δ) hl

end FiniteReadings

namespace Isomorphism

open FiniteReadings

variable {Δ Γ : E} (e : Δ.val.Isomorphism Γ.val)
  {l : List (Fin Δ.val.cells)}

theorem path {s t : Auxiliary (factorDimension E V N M)}
    {u : Δ.val.EdgeValues (V × Fin N)}
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Δ) u l s t) :
    EvaluationPath (tables (A := A) (hn := hn) (p := p) Γ) (u ∘ e.edge.symm)
      (l.map e.cell) s t := by
  induction h with
  | nil => exact .nil _
  | @cons i l s t r hi _ ih =>
    refine .cons ?_ ih
    erw [applies_iff_transition] at hi ⊢
    apply hi.transport (e.rule i).symm
    · funext j
      exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.rule i).symm)) rfl
    · intro j k hj
      unfold labelledInput
      dsimp only [Function.comp_apply]
      rw [← e.input hj, e.label, Equiv.symm_apply_apply]
    · intro j k hj
      unfold outputValues
      rw [Function.comp_apply, ← e.output hj, Equiv.symm_apply_apply]

theorem solution {R : FiniteReadings E A p hn D} {x y : Fin D}
    (h : R.Solution Δ l x y) : R.Solution Γ (l.map e.cell) x y := by
  obtain ⟨u, hx, hy, hp, hc⟩ := h
  refine ⟨u ∘ e.edge.symm, ?_, ?_, e.path hp, hc⟩
  · intro j
    rw [Function.comp_apply, ← e.start, Equiv.symm_apply_apply, hx]
  · intro j
    dsimp only [Function.comp_apply]
    rw [← e.finish, e.label, Equiv.symm_apply_apply]
    exact hy j

end Isomorphism

end

end B0190.Statements.Diagram
