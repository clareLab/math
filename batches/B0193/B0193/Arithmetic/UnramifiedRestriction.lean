module

public import B0193.Algebra.AbelianProPMap
public import B0193.Arithmetic.OrdinaryConjugation
public import B0193.Arithmetic.UnramifiedModule
import Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace B0193

theorem unramified_restriction : Statements.UnramifiedRestriction := by
  intro p hp K Ω _ _ _ _ _ H _ hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let S := H.subtype ⁻¹' ordinaryRelations K Ω
  let U := unramifiedKernel K Ω p H
  have hc : IsClosed (U : Set H) := (abelian_pro_p_quotient p H S).1
  refine ⟨⟨?_⟩, (hc.isCompact.image continuous_subtype_val).isClosed, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ g
    let f : H →* H := (MulAut.conjNormal g).toMonoidHom
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    have hs : Set.MapsTo f S S := fun y hy => ordinary_conjugation K Ω y.val g hy
    exact ⟨f x, (abelian_pro_p_map p H H S S f hf hs).1 hx, rfl⟩
  · intro J h
    let T := J.subtype ⁻¹' ordinaryRelations K Ω
    have hi : Continuous (Subgroup.inclusion h) :=
      continuous_subtype_val.subtype_mk _
    exact (abelian_pro_p_map p H J S T (Subgroup.inclusion h) hi (fun _ hx => hx)).2

end B0193
