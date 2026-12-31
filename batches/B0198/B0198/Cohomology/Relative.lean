module

public import B0198.Cohomology.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0198.Cohomology

theorem extendCharacter {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (f : A →+ Circle) (h : p.ker ≤ f.ker) :
    ∃ F : B →+ Circle, ∀ a, F (p a) = f a := by
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible Circle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift p) (QuotientAddGroup.kerLift_injective p)
    (QuotientAddGroup.lift p.ker f h)
  exact ⟨F, fun a => DFunLike.congr_fun hF (QuotientAddGroup.mk a)⟩

theorem relativeExtension : Statements.RelativeExtension := by
  intro V X Y r S f
  constructor
  · rintro ⟨F, hf⟩ z hz
    rw [← hf, (QuotientAddGroup.eq_zero_iff _).mpr hz, map_zero]
  · intro h
    apply extendCharacter ((QuotientAddGroup.mk' (relativeBoundaries r)).comp S.subtype) f
    intro z hz
    exact h z ((QuotientAddGroup.eq_zero_iff _).mp hz)

end B0198.Cohomology
