module

public import B0194.Rank.VertexProjection

@[expose] public noncomputable section

namespace B0194

universe u v

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}
  {D : Submodule ℂ (L2 ((κ ⊕ ε) × G))} {Y : Submodule ℂ (L2 (ρ × G))}

theorem TreeAction.IsAdmissiblePair.cutDomain_le (h : T.IsAdmissiblePair row edge M D Y)
    (hk : M.ker ≤ D) : cutDomain T edge M.ker ≤ D := by
  intro x hx
  refine (hasSum_l2Select_fibre (coordinateGroup (G := G) edge) x).mem h.1.1 fun o => ?_
  rcases o with _ | f
  · rw [coordinateGroup_preimage_none]
    refine h.2.2.1 _ fun j g => ?_
    rw [l2Select_apply, Set.indicator_of_notMem]
    exact Bool.false_ne_true
  · rw [coordinateGroup_preimage_some]
    have he : edgeSpace T edge M.ker f ≤ D := by
      refine Submodule.topologicalClosure_minimal _ ?_ h.1.1
      rintro _ ⟨z, hz, rfl⟩
      exact h.2.2.2.1 f z (hk hz) _ (coe_l2Select _ _)
    exact he (mem_cutDomain.mp hx f)

theorem TreeAction.IsAdmissiblePair.cutImage_le (h : T.IsAdmissiblePair row edge M D Y)
    (hk : M.ker ≤ D) : cutImage T edge M ≤ Y := by
  refine Submodule.topologicalClosure_minimal _ ?_ h.2.1.1
  rintro _ ⟨z, hz, rfl⟩
  exact h.2.2.2.2.2 z (h.cutDomain_le hk hz)

variable [Fintype κ] [Fintype ε] [Fintype ρ]

theorem TreeAction.IsIncidenceOperator.rank_eq (hM : T.IsIncidenceOperator row loc edge M) :
    vnDim M.range = (Fintype.card (κ ⊕ ε) : ℝ) - vnDim (cutDomain T edge M.ker) +
      vnDim (cutImage T edge M) := by
  have ha := vnDim_range_add_vnDim_ker M hM.commutes
  have hb := vnDim_map_add_vnDim_ker_inf M hM.commutes (cutDomain T edge M.ker)
    (isClosed_cutDomain _ _) (isRightInvariant_cutDomain _ hM.invariant_ker)
  rw [inf_eq_left.mpr (le_cutDomain edge M.ker)] at hb
  rw [cutImage, vnDim_closure]
  linarith

theorem TreeAction.IsIncidenceOperator.rank_le_and_eq (hM : T.IsIncidenceOperator row loc edge M)
    (h : T.IsAdmissiblePair row edge M D Y) :
    vnDim M.range ≤ (Fintype.card (κ ⊕ ε) : ℝ) - vnDim D + vnDim Y ∧
      (vnDim M.range = (Fintype.card (κ ⊕ ε) : ℝ) - vnDim D + vnDim Y →
        cutDomain T edge M.ker ≤ D ∧ cutImage T edge M ≤ Y) := by
  have hd := (isInvariantSpace_iff D).mp h.1
  have ha := vnDim_range_add_vnDim_ker M hM.commutes
  have hb := vnDim_map_add_vnDim_ker_inf M hM.commutes D hd.1 hd.2
  have hmap : D.map (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G)) ≤ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.2.2.2.2.2 x hx
  have hc := vnDim_mono hmap
  have he := vnDim_mono (show M.ker ⊓ D ≤ M.ker from inf_le_left)
  refine ⟨by linarith, fun heq => ?_⟩
  let A : InvariantSubspace (κ ⊕ ε) G := ⟨M.ker, M.isClosed_ker, hM.invariant_ker⟩
  let B : InvariantSubspace (κ ⊕ ε) G := ⟨D, hd⟩
  have hab : A ⊓ B = A := by
    refine InvariantSubspace.eq_of_le_of_dim_le _ _ inf_le_left ?_
    rw [InvariantSubspace.dim, InvariantSubspace.dim, InvariantSubspace.val_inf]
    change vnDim M.ker ≤ vnDim (M.ker ⊓ D)
    linarith
  have hk : M.ker ≤ D := (inf_eq_left.mp hab : A ≤ B)
  exact ⟨h.cutDomain_le hk, h.cutImage_le hk⟩

theorem tree_minimum : Statements.TreeMinimum.{u, v} := by
  intro G _ T ρ κ ε _ _ _ row loc edge M hM
  exact ⟨_, _, hM.admissible, hM.rank_eq, fun _ _ h => hM.rank_le_and_eq h⟩

end B0194
