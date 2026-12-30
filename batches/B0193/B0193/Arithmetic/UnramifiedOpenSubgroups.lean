module

public import B0193.Arithmetic.BoundedUnramifiedExtensions
public import B0193.Arithmetic.OrdinaryRelationsRestriction
public import B0193.Arithmetic.FiniteUnramified
import Mathlib.FieldTheory.Galois.Infinite

public section

open NumberField

namespace B0193

theorem unramified_open_subgroups : Statements.UnramifiedOpenSubgroups := by
  intro K Ω _ _ _ _ _ n
  let G := Ω ≃ₐ[K] Ω
  refine ((bounded_unramified_extensions K Ω n).image
    IntermediateField.fixingSubgroup).subset ?_
  rintro H ⟨ho, hn, hd, hi⟩
  let U : ClosedSubgroup G := ⟨H, H.isClosed_of_isOpen ho⟩
  let E := IntermediateField.fixedField U.toSubgroup
  have he : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField U
  obtain ⟨hE, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [he]; exact ⟨ho, hn⟩)
  refine ⟨E, ⟨hE, ?_, ?_⟩, he⟩
  · rwa [E.finrank_eq_fixingSubgroup_index, he]
  let : NumberField E := NumberField.of_module_finite K E
  apply (finite_unramified K E).mp
  rw [← (ordinary_relations_restriction K Ω E).1]
  rintro _ ⟨x, hx, rfl⟩
  rw [← MonoidHom.mem_ker, E.restrictNormalHom_ker, he]
  exact hi hx

end B0193
