module

public import B0192.GraphRing.CommutationRelations
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

public section

namespace B0192

universe u

variable {ι G D : Type u} [Group G] [Group D]

theorem hereditarily_embeddable_right_angled_artin_group
    (R : Set (FreeGroup ι)) (h : ∀ r ∈ R, ∃ i j : ι,
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) :
    IsHereditarilyHughesFreeEmbeddable (PresentedGroup R) := by
  let g : ι → PresentedGroup R := PresentedGroup.of
  apply hereditarily_embeddable_of_commutation_relations g _ (PresentedGroup.closure_range_of R)
  intro B _ f hf
  have he (r) (hr : r ∈ R) : FreeGroup.lift f r = 1 := by
    obtain ⟨i, j, rfl⟩ := h r hr
    have hu := PresentedGroup.one_of_mem hr
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at hu
    have hv := hf i j hu
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hv.eq, mul_inv_cancel_right,
      mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup he, fun _ => PresentedGroup.toGroup.of he⟩

theorem hereditarily_embeddable_semidirectProduct (φ : D →* MulAut G)
    (hg : IsHereditarilyHughesFreeEmbeddable G)
    (hd : IsHereditarilyHughesFreeEmbeddable D) :
    IsHereditarilyHughesFreeEmbeddable (SemidirectProduct G D φ) := by
  apply isHereditarilyHughesFreeEmbeddable_of_ker SemidirectProduct.rightHom _ hd
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv
    (MonoidHom.ofInjective SemidirectProduct.inl_injective) hg

theorem hereditarily_embeddable_artin_extension {α : Type u}
    (R : Set (FreeGroup ι)) (h : ∀ r ∈ R, ∃ i j : ι,
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
    (L : Subgroup (FreeGroup α)) (φ : L →* MulAut (PresentedGroup R)) :
    IsHereditarilyHughesFreeEmbeddable (SemidirectProduct (PresentedGroup R) L φ) :=
  hereditarily_embeddable_semidirectProduct φ
    (hereditarily_embeddable_right_angled_artin_group R h)
    (isHereditarilyHughesFreeEmbeddable_of_injective L.subtype L.subtype_injective
      (isHereditarilyHughesFreeEmbeddable_freeGroup α))

end B0192
