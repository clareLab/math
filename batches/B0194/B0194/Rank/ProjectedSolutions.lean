module

public import B0194.Rank.SimultaneousSelection
public import B0194.Rank.VertexProjection

@[expose] public noncomputable section

namespace B0194

open Matrix PPSubspace

universe u v w

variable {ι κ μ : Type v} {G : Type*} [Group G] [Fintype ι] [Fintype κ] [Fintype μ]

theorem projectedKernel_eq_closure (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    ((projectedKernel A B).1 : Set (L2 (κ × G))) =
      closure {x : L2 (κ × G) | ∃ y : L2 (μ × G), convolve A ⇑x = convolve B ⇑y} := by
  change closure (↑((convolveCLM (fromCols A B)).ker.map
      (firstProjection κ μ G).toLinearMap) : Set (L2 (κ × G))) = _
  apply congrArg closure
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change convolveCLM (fromCols A B) z = 0 at hz
    rw [convolveCLM_fromCols, add_eq_zero_iff_eq_neg, ← map_neg] at hz
    refine ⟨-(secondProjection κ μ G z), ?_⟩
    rw [← convolveCLM_apply, ← convolveCLM_apply]
    exact congrArg (fun w : L2 (ι × G) => (w : ι × G → ℂ)) hz
  · rintro ⟨y, hy⟩
    rw [← convolveCLM_apply, ← convolveCLM_apply] at hy
    obtain ⟨z, hx, hz⟩ := exists_pair x (-y)
    refine ⟨z, ?_, hx⟩
    change convolveCLM (fromCols A B) z = 0
    rw [convolveCLM_fromCols, hx, hz, map_neg, lp.ext hy, add_neg_cancel]

theorem isProjectedSolution_iff (X : InvariantSubspace ι G) :
    IsProjectedSolution X.1 ↔ IsPP X := by
  constructor
  · rintro ⟨ρ, τ, _, _, A, B, he⟩
    rw [← projectedKernel_eq_closure] at he
    exact ⟨ρ, τ, inferInstance, inferInstance, A, B, Subtype.ext (SetLike.coe_injective he)⟩
  · rintro ⟨ρ, τ, _, _, A, B, rfl⟩
    exact ⟨ρ, τ, inferInstance, inferInstance, A, B, projectedKernel_eq_closure A B⟩

theorem mapsByConvolution_iff (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (X : Submodule ℂ (L2 (κ × G))) (Y : Submodule ℂ (L2 (ι × G))) :
    MapsByConvolution A X Y ↔ ∀ x ∈ X, convolveCLM A x ∈ Y := by
  constructor
  · exact fun h x hx => h _ hx _ (convolveCLM_apply A x)
  · intro h x hx y hy
    rw [show y = convolveCLM A x from lp.ext (hy.trans (convolveCLM_apply A x).symm)]
    exact h _ hx

theorem simultaneous_selection : Statements.SimultaneousSelection.{u, v, w} := by
  intro G _ d hp hd I _ J _ W hw c
  let V : ∀ i, InvariantSubspace (J i) G := fun i =>
    ⟨W i, (TreeAction.isInvariantSpace_iff _).mp (hw i)⟩
  obtain ⟨t, ht, he⟩ := weighted_selection hd hp V c
  refine ⟨fun i => (selection (V i) t).1, ?_, ?_, he⟩
  · intro i
    have hs := (selection_mem (V i) t).isPP hd hp
    refine ⟨(TreeAction.isInvariantSpace_iff _).mpr (selection (V i) t).2,
      (isProjectedSolution_iff _).mpr hs, hs.dimension hd, fun h => ?_⟩
    have hV := ((isProjectedSolution_iff (V i)).mp h).closure
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact congrArg Subtype.val (selection_self_one hV)
    · exact congrArg Subtype.val (selection_self hV ht.1 hlt)
  · intro i j M hM
    rw [mapsByConvolution_iff] at hM ⊢
    exact matrix_selection M (W := V i) (V := V j) hM t

end B0194
