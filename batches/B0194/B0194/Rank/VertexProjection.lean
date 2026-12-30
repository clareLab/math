module

public import B0194.Rank.IncidenceOperator

@[expose] public noncomputable section

namespace B0194

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}

theorem TreeAction.isInvariantSpace_iff (D : Submodule ℂ (L2 (κ × G))) :
    TreeAction.IsInvariantSpace D ↔ IsClosed (D : Set (L2 (κ × G))) ∧ IsRightInvariant D := by
  constructor
  · exact fun h => ⟨h.1, fun g x hx => h.2 g x hx _ fun _ => rfl⟩
  · rintro ⟨hc, hi⟩
    refine ⟨hc, fun g x hx y he => ?_⟩
    rw [show y = rightTranslate g x from lp.ext (funext he)]
    exact hi g x hx

def cutImage (T : TreeAction G) (edge : ε → T.V × T.V)
    (M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)) : Submodule ℂ (L2 (ρ × G)) :=
  ((cutDomain T edge M.ker).map
    (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure

namespace TreeAction.IsIncidenceOperator

variable (hM : T.IsIncidenceOperator row loc edge M)
include hM

theorem local_image (w : T.V) (x : L2 ((κ ⊕ ε) × G)) :
    l2Select (rowCoords T row {w}) (M (l2Select localCoords x)) ∈ cutImage T edge M := by
  let S := colCoords T loc edge {w}
  refine Submodule.le_topologicalClosure _ ⟨_, l2Select_localCoords_mem_cutDomain
    (edge := edge) (P := M.ker) (l2Select S x), ?_⟩
  change M (l2Select localCoords (l2Select S x)) = _
  refine lp.ext (funext fun p => ?_)
  rw [l2Select_apply]
  by_cases hp : p ∈ rowCoords T row {w}
  · rw [Set.indicator_of_mem hp]
    refine hM.congr_at p fun q hq => ?_
    obtain ⟨j, g⟩ := q
    rcases j with j | j
    · have hq' : g⁻¹ • loc j = p.2⁻¹ • row p.1 := hq
      have hs : (Sum.inl j, g) ∈ S := hq'.trans hp
      have hl : (Sum.inl j, g) ∈ localCoords (ε := ε) := rfl
      rw [l2Select_apply, l2Select_apply, Set.indicator_of_mem hl, Set.indicator_of_mem hl,
        l2Select_apply, Set.indicator_of_mem hs]
    · have hl : (Sum.inr j, g) ∉ localCoords (κ := κ) := Bool.false_ne_true
      rw [l2Select_apply, l2Select_apply, Set.indicator_of_notMem hl, Set.indicator_of_notMem hl]
  · rw [Set.indicator_of_notMem hp]
    refine hM.2.2 p _ fun q hq => ?_
    rw [l2Select_l2Select, l2Select_apply, Set.indicator_of_notMem]
    obtain ⟨j, g⟩ := q
    rcases j with j | j
    · have hq' : g⁻¹ • loc j = p.2⁻¹ • row p.1 := hq
      exact fun he => hp (hq'.symm.trans he.2)
    · exact fun he => Bool.false_ne_true he.1

theorem edge_projection (w : T.V) (f : Sym2 T.V) {x : L2 ((κ ⊕ ε) × G)}
    (hx : x ∈ cutDomain T edge M.ker) :
    l2Select (rowCoords T row {w}) (M (l2Select (edgeCoords T edge f) x)) ∈ cutImage T edge M := by
  by_cases hf : ∃ u, T.graph.Adj u w ∧ s(u, w) = f
  · obtain ⟨u, huw, rfl⟩ := hf
    exact hM.edge_image huw (mem_cutDomain.mp hx _)
  · suffices l2Select (rowCoords T row {w}) (M (l2Select (edgeCoords T edge f) x)) = 0 by
      rw [this]
      exact Submodule.zero_mem _
    apply l2Select_eq_zero
    intro p hp
    refine hM.2.2 p _ fun q hq => ?_
    rw [l2Select_apply, Set.indicator_of_notMem]
    obtain ⟨j, g⟩ := q
    rcases j with j | j
    · exact id
    · intro he
      have e : s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) = f := he
      have ha := T.adj_smul g⁻¹ (hM.1 j)
      have hw : p.2⁻¹ • row p.1 = w := hp
      change g⁻¹ • (edge j).1 = p.2⁻¹ • row p.1 ∨ g⁻¹ • (edge j).2 = p.2⁻¹ • row p.1 at hq
      rw [hw] at hq
      rcases hq with h | h
      · rw [h] at ha e
        exact hf ⟨_, ha.symm, (Sym2.eq_swap).trans e⟩
      · rw [h] at ha e
        exact hf ⟨_, ha, e⟩

theorem vertex_projection (w : T.V) {y : L2 (ρ × G)} (hy : y ∈ cutImage T edge M) :
    l2Select (rowCoords T row {w}) y ∈ cutImage T edge M := by
  let P := l2Select (rowCoords T row {w})
  have h : cutImage T edge M ≤ (cutImage T edge M).comap
      (P : L2 (ρ × G) →ₗ[ℂ] L2 (ρ × G)) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.isClosed_topologicalClosure _).preimage P.continuous)
    rintro _ ⟨x, hx, rfl⟩
    have hs := (P.comp M).hasSum (hasSum_l2Select_fibre (coordinateGroup (G := G) edge) x)
    change P (M x) ∈ cutImage T edge M
    refine hs.mem (Submodule.isClosed_topologicalClosure _) fun o => ?_
    rcases o with _ | f
    · rw [coordinateGroup_preimage_none]
      exact hM.local_image w x
    · rw [coordinateGroup_preimage_some]
      exact hM.edge_projection w f hx
  exact h hy

theorem admissible : T.IsAdmissiblePair row edge M (cutDomain T edge M.ker)
    (cutImage T edge M) := by
  have hi := isRightInvariant_cutDomain edge hM.invariant_ker
  refine ⟨(isInvariantSpace_iff _).mpr ⟨isClosed_cutDomain _ _, hi⟩,
    (isInvariantSpace_iff _).mpr ⟨Submodule.isClosed_topologicalClosure _, ?_⟩,
    ?_, ?_, ?_, fun x hx => Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩⟩
  · apply IsRightInvariant.closure
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hi g x hx, hM.commutes g x⟩
  · intro x hx
    have e : l2Select localCoords x = x := by
      apply l2Select_eq_self
      rintro ⟨j, g⟩ hj
      rcases j with j | j
      · exact absurd rfl hj
      · exact hx j g
    exact e ▸ l2Select_localCoords_mem_cutDomain (T := T) (edge := edge) (P := M.ker) x
  · intro f x hx y he
    have e : y = l2Select (edgeCoords T edge f) x :=
      lp.ext (he.trans (coe_l2Select _ _).symm)
    rw [e]
    exact l2Select_edgeCoords_mem_cutDomain hx f
  · intro w x hx y he
    have e : y = l2Select (rowCoords T row {w}) x :=
      lp.ext (he.trans (coe_l2Select _ _).symm)
    rw [e]
    exact hM.vertex_projection w hx

end TreeAction.IsIncidenceOperator

end B0194
