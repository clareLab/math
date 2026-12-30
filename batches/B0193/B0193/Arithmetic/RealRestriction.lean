module

public import B0193.Statements.Main
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

public section

namespace B0193

theorem real_restriction : Statements.RealRestriction := by
  intro K Ω _ _ _ _ _ E _
  apply Set.ext
  intro σ
  constructor
  · rintro ⟨g, ⟨w, hw⟩, rfl⟩
    refine ⟨w.comp (algebraMap E Ω), fun x => ?_⟩
    exact (congrArg w (AlgEquiv.restrictNormal_commutes g E x)).trans (hw _)
  rintro ⟨v, hv⟩
  let : Algebra E ℂ := v.toAlgebra
  let : Algebra.IsAlgebraic E Ω := ⟨fun x =>
    IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩
  let w : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[E] ℂ).toRingHom
  have hw (x : E) : w (algebraMap E Ω x) = v x :=
    (IsAlgClosed.lift : Ω →ₐ[E] ℂ).commutes x
  have he : w.comp (algebraMap K Ω) =
      ((starRingEnd ℂ).comp w).comp (algebraMap K Ω) := by
    ext x
    change w (algebraMap K Ω x) = star (w (algebraMap K Ω x))
    rw [IsScalarTower.algebraMap_apply K E Ω, hw, ← hv, σ.commutes]
  obtain ⟨g, hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq _ _ he
  have hc (x : Ω) : w (g.symm x) = star (w x) := DFunLike.congr_fun hg x
  refine ⟨g.symm, ⟨w, hc⟩, AlgEquiv.ext fun x => v.injective ?_⟩
  rw [hv, ← hw, ← hw x]
  exact (congrArg w (AlgEquiv.restrictNormal_commutes g.symm E x)).trans (hc _)

end B0193
