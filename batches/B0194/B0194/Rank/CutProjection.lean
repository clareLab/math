module

public import B0194.Rank.FiniteEdgeCenter
public import B0194.Rank.FibreRange

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace Classical

variable {α G : Type*} [Group G]

theorem support_starProjection_single {X : Submodule ℂ (L2 α)}
    (hc : IsClosed (X : Set (L2 α))) {S : Set α} (hs : ∀ x ∈ X, l2Select S x ∈ X)
    [DecidableEq α] {p : α} (hp : p ∈ S) :
    Function.support (X.topologicalClosure.starProjection (lp.single 2 p 1) : α → ℂ) ⊆ S := by
  let f := (Subtype.val : S → α)
  have he : Set.range f = S := Subtype.range_val
  have hh : ∀ x ∈ X, l2Select (Set.range f) x ∈ X := by rwa [he]
  have h := starProjection_fibreSpace f Subtype.val_injective X hc hh
    (lp.single 2 (⟨p, hp⟩ : S) 1)
  rw [l2Extend_single] at h
  change X.topologicalClosure.starProjection (lp.single 2 p 1) = _ at h
  rw [h]
  intro a ha
  by_contra hn
  exact ha (l2Extend_apply_of_not_mem _ _ _ a fun j hj => hn (hj ▸ j.property))

variable {T : TreeAction G} {ρ κ ε : Type*} [Fintype ε] {edge : ε → T.V × T.V}

theorem finite_support_cutProjection [DecidableEq (κ ⊕ ε)]
    (h : ∀ j, T.graph.Adj (edge j).1 (edge j).2)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e))
    (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) (i : κ ⊕ ε) :
    (Function.support ((cutDomain T edge P).topologicalClosure.starProjection
      (lp.single 2 (i, 1) 1) : (κ ⊕ ε) × G → ℂ)).Finite := by
  rcases i with j | j
  · have hm : lp.single 2 ((Sum.inl j : κ ⊕ ε), (1 : G)) (1 : ℂ) ∈ cutDomain T edge P := by
      have hh := l2Select_localCoords_mem_cutDomain (T := T) (edge := edge) (P := P)
        (lp.single 2 (Sum.inl j, 1) (1 : ℂ))
      rw [l2Select_eq_self] at hh
      · exact hh
      · intro a ha
        exact lp.single_apply_ne _ _ _ fun he => ha (he.symm ▸ rfl)
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hm)]
    refine (Set.finite_singleton ((Sum.inl j : κ ⊕ ε), (1 : G))).subset fun a ha => ?_
    by_contra hn
    exact ha (lp.single_apply_ne _ _ _ hn)
  · let f := s((1 : G)⁻¹ • (edge j).1, (1 : G)⁻¹ • (edge j).2)
    refine (finite_edgeCoords h hf f).subset ?_
    exact support_starProjection_single (isClosed_cutDomain _ _)
      (fun _ hx => l2Select_edgeCoords_mem_cutDomain hx f) rfl

theorem range_closure_projection {X : Submodule ℂ (L2 α)}
    (hc : IsClosed (X : Set (L2 α))) :
    X.topologicalClosure.starProjection.range.topologicalClosure = X := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ hc) ?_
  · rintro _ ⟨x, rfl⟩
    exact hc.submodule_topologicalClosure_eq.le (X.topologicalClosure.starProjection_apply_mem x)
  · intro x hx
    exact Submodule.le_topologicalClosure _ ⟨x,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hx)⟩

omit [Group G] in
theorem range_comp_projection (M : L2 (κ × G) →L[ℂ] L2 (ρ × G))
    {X : Submodule ℂ (L2 (κ × G))} (hc : IsClosed (X : Set (L2 (κ × G)))) :
    (M ∘L X.topologicalClosure.starProjection).range = X.map M.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, hc.submodule_topologicalClosure_eq.le
      (X.topologicalClosure.starProjection_apply_mem x), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, congrArg M (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ hx))⟩

end B0194
