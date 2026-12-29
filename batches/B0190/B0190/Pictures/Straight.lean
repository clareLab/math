module

public import B0190.Pictures.Readings
public import Mathlib.Algebra.Group.Pi.Basic

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α}

theorem IsComposite.of_mul {Δ Γ Θ : Diagram P G a a} (h : Δ.IsComposite Γ Θ) :
    (PresentedGroup.of Δ : DiagramGroup P G a) * PresentedGroup.of Γ = PresentedGroup.of Θ := by
  apply eq_of_mul_inv_eq_one
  have hr : FreeGroup.of Δ * FreeGroup.of Γ * (FreeGroup.of Θ)⁻¹ ∈ diagramRelations P G a :=
    Or.inr ⟨Δ, Γ, Θ, h, rfl⟩
  simpa only [PresentedGroup.of, map_mul, map_inv] using PresentedGroup.one_of_mem hr

theorem of_eq_of_relation {Δ Γ : Diagram P G a a}
    (h : Δ.Isomorphic Γ ∨ Δ.IsDipoleDeletion Γ) :
    (PresentedGroup.of Δ : DiagramGroup P G a) = PresentedGroup.of Γ := by
  apply eq_of_mul_inv_eq_one
  have hr : FreeGroup.of Δ * (FreeGroup.of Γ)⁻¹ ∈ diagramRelations P G a :=
    Or.inl ⟨Δ, Γ, h, rfl⟩
  simpa only [PresentedGroup.of, map_mul, map_inv] using PresentedGroup.one_of_mem hr

variable (P G a)

theorem isComposite_straight (l k : ∀ i, G (a.get i)) :
    (straight G P a l).IsComposite (straight G P a k) (straight G P a (l * k)) := by
  refine ⟨Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0), fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, ?_, fun _ _ i => Fin.elim0 i⟩
  rintro ⟨⟨_ | c, i⟩, hi⟩ s hs
  · have he : s = Site.boundary _ ⟨i, hi⟩ := Subtype.ext hs
    subst s
    refine ⟨fun h => ?_, fun _ t ht => ?_⟩
    · change false = true at h
      contradiction
    · have he : t = Site.boundary _ ⟨i, hi⟩ := Subtype.ext ht
      subst t
      exact ⟨rfl, a.get ⟨i, hi⟩, l ⟨i, hi⟩, k ⟨i, hi⟩, rfl, rfl, rfl⟩
  · exact Fin.elim0 c

def straightHom (g : Geometry) : (∀ i, G (a.get i)) →* pictureProduct P G g a where
  toFun l := ⟨PresentedGroup.of (straight G P a l),
    Subgroup.subset_closure ⟨_, readable_straight G a l, rfl⟩⟩
  map_mul' l k := Subtype.ext (isComposite_straight P G a l k).of_mul.symm
  map_one' := by
    apply Subtype.ext
    have hh := (isComposite_straight P G a 1 1).of_mul
    rw [one_mul] at hh
    exact mul_left_cancel (hh.trans (mul_one _).symm)

end Diagram

end

end B0190.Statements
