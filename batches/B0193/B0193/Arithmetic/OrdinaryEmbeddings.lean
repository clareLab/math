module

public import B0193.Arithmetic.OrdinaryPrimaryComponent
public import B0193.Arithmetic.OrdinaryUnramified
import Mathlib.FieldTheory.Normal.Closure

public section

open NumberField

namespace B0193

theorem ordinary_embeddings : Statements.OrdinaryEmbeddings := by
  intro p hp K Ω _ _ _ _ _ E _ _ _ hf hi G D f P
  let : NumberField E := NumberField.of_module_finite K E
  have he := (ordinary_unramified K E).mpr ⟨hf, hi⟩
  refine Iff.trans ?_ (ordinary_primary_component p K Ω E he)
  constructor
  · rintro h L ⟨hL, hG, hc, hP, hr⟩
    let : NumberField L := NumberField.of_module_finite K L
    obtain ⟨hu, hv⟩ := (ordinary_unramified K L).mp hr
    obtain ⟨σ⟩ := h L hc hP hu hv
    have eq : (E.val.comp σ).fieldRange = L := AlgHom.fieldRange_of_normal _
    intro x hx
    obtain ⟨y, rfl⟩ := show x ∈ (E.val.comp σ).fieldRange from eq.symm ▸ hx
    exact (σ y).property
  · intro h L _ _ hc hP hu hv
    let : NumberField L := NumberField.of_module_finite K L
    have hr := (ordinary_unramified K L).mpr ⟨hu, hv⟩
    exact ⟨IntermediateField.inclusion (h L ⟨inferInstance, inferInstance, hc, hP, hr⟩)⟩

end B0193
