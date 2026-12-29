module

public import B0190.Pictures.Edges
public import B0190.Statements.Criteria

@[expose] public section

namespace B0190

noncomputable section

open Statements
open B0062.Statements (IsSofic IsLinearSofic)

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])

include h in
omit [∀ x, Group (G x)] in
theorem cells_eq_zero_of_empty {b : List α} (Δ : Diagram P G [] b) : Δ.cells = 0 := by
  by_contra! hne
  obtain ⟨⟨⟨o, i⟩, hi⟩, ho, _⟩ := exists_top_edge h Δ (Nat.pos_of_ne_zero hne)
  change o = none at ho
  subst o
  exact Nat.not_lt_zero _ hi

include h in
theorem isComposite_empty (Δ : Diagram P G [] []) : Δ.IsComposite Δ Δ := by
  have hc := cells_eq_zero_of_empty h Δ
  let : IsEmpty (Fin Δ.cells) := ⟨fun i => by have := i.isLt; omega⟩
  let : IsEmpty (Site (P.sourceWord [] Δ.rule)) := ⟨by
    rintro ⟨⟨_ | i, n⟩, hn⟩
    · exact Nat.not_lt_zero _ hn
    · exact isEmptyElim i⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i, fun i => isEmptyElim i,
    fun s => isEmptyElim s, fun s => isEmptyElim s⟩

include h in
theorem subsingleton_diagramGroup_empty : Subsingleton (DiagramGroup P G []) := by
  have he (Δ : Diagram P G [] []) : (PresentedGroup.of Δ : DiagramGroup P G []) = 1 := by
    have hh : FreeGroup.of Δ * FreeGroup.of Δ * (FreeGroup.of Δ)⁻¹ ∈ diagramRelations P G [] :=
      Or.inr ⟨Δ, Δ, Δ, isComposite_empty h Δ, rfl⟩
    rw [mul_inv_cancel_right] at hh
    exact PresentedGroup.one_of_mem hh
  have ht (x : DiagramGroup P G []) : x = 1 :=
    Subgroup.mem_bot.mp (PresentedGroup.generated_by _ ⊥
      (fun Δ => Subgroup.mem_bot.mpr (he Δ)) x)
  exact ⟨fun x y => (ht x).trans (ht y).symm⟩

include h in
theorem pictureProduct_empty (g : Geometry) (k : Type*) [Field k] :
    IsSofic (pictureProduct P G g []) ∧ IsLinearSofic k (pictureProduct P G g []) := by
  have : Subsingleton (DiagramGroup P G []) := subsingleton_diagramGroup_empty h
  have hn (x : pictureProduct P G g []) : x = 1 := Subtype.ext (Subsingleton.elim _ _)
  constructor
  · intro F ε hε
    refine ⟨1, fun _ => 1, by decide, rfl, fun x _ y _ => ?_, fun x _ hx => (hx (hn x)).elim⟩
    simpa using hε.le
  · refine ⟨fun _ => 1, fun _ _ => one_pos, fun F ε hε => ?_⟩
    refine ⟨1, fun _ => 1, by decide, rfl, fun x _ y _ => ?_, fun x _ hx => (hx (hn x)).elim⟩
    simpa using hε.le

end

end B0190
