module

public import B0194.Rank.CoamenableEdges
public import B0194.Rank.LocalSubgroups

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {G H : Type u} [Group G] [Group H]

theorem rankGroup_subgroup_le (k : Subfield ℂ) (K : Subgroup G) :
    rankGroup k K ≤ rankGroup k G := by
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, B, rfl⟩
  exact AddSubgroup.subset_closure ⟨m, n, _, tau_map_subtype k K B⟩

theorem vnRank_mem_rankGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) : vnRank M ∈ rankGroup ⊤ G := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  obtain ⟨B, he⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) (M.submatrix e f)
  exact AddSubgroup.subset_closure ⟨_, _, B, (congrArg vnRank he).trans
    (vnRank_submatrix_equiv M e f)⟩

theorem rankGroup_le_complex (k : Subfield ℂ) : rankGroup k G ≤ rankGroup ⊤ G := by
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  exact vnRank_mem_rankGroup (A.map (toComplex k))

theorem rankGroup_le_of_embedding (f : H →* G) (hf : Function.Injective f) :
    rankGroup ⊤ H ≤ rankGroup ⊤ G := by
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  rw [tau, ← vnRank_map_hom hf]
  exact vnRank_mem_rankGroup _

theorem IsPP.dim_mem_rankGroup {ι : Type u} [Fintype ι] {X : InvariantSubspace ι G}
    (h : IsPP X) : dim X ∈ rankGroup ⊤ G := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := h
  rw [dim_projectedKernel, SylvesterRank.ppLength, rankOf_vnRankSylvester,
    rankOf_vnRankSylvester]
  exact (rankGroup ⊤ G).add_mem ((rankGroup ⊤ G).sub_mem
    (finiteOrderGroup_le_rankGroup _ (natCast_mem_finiteOrderGroup _))
    (vnRank_mem_rankGroup _)) (vnRank_mem_rankGroup _)

theorem finite_common_denominator {ι : Type u} [Fintype ι] (K : ι → Subgroup G)
    (hd : ∀ i, ∃ d, 0 < d ∧ RankDenominator (K i) d) :
    ∃ d, 0 < d ∧ ∀ i, RankDenominator (K i) d := by
  classical
  choose d hp hr using hd
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hp i, fun i => ?_⟩
  exact (hr i).of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

namespace TreeAction

variable {T : TreeAction G}
  (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))
  (hd : ∀ v, ∃ d, 0 < d ∧ RankDenominator (T.stab v) d)
  (L : AddSubgroup ℝ) (hl : ∀ v, rankGroup ⊤ (T.stab v) ≤ L)

include hs hd hl

theorem incident_rank_mem {ρ ε : Type u} {κ : Type} [Fintype ρ] [Fintype ε] [Fintype κ]
    {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (hm : IsIncidence T row loc edge M) :
    vnRank M ∈ L := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have ha (a : C.A) : ∃ v, C.H a ≤ T.stab v := by
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact ⟨loc j, fun _ hg => Position.vertex.inj (T := T) hg⟩
    · exact ⟨(edge j).1, fun g hg => (fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1⟩
  obtain ⟨d, hp, hk⟩ := finite_common_denominator (Sum.elim C.H R.H) (by
    rintro (a | b)
    · obtain ⟨v, h⟩ := ha a
      obtain ⟨n, hn, hv⟩ := hd v
      exact ⟨n, hn, hv.comap _ (Subgroup.inclusion_injective h)⟩
    · exact hd (R.r b))
  have hc : ∀ a, RankDenominator (C.H a) d := fun a => hk (Sum.inl a)
  have hr : ∀ b, RankDenominator (R.H b) d := fun b => hk (Sum.inr b)
  have ho := hm.isIncidenceOperator
  obtain ⟨W, Y, h, he⟩ := ho.attainsMinimum C R
  obtain ⟨t, ht⟩ := C.exists_selected_minimum R hp hc hr W Y
  have hu := C.rank_le R _ (convolveCLM_commutes M) ho.respectsStabilizers
    (mapsTo_selection_of_incidence C R hs ho h t)
  have he' : vnRank M =
      (Fintype.card (κ ⊕ ε) : ℝ) - C.total (C.selectPP W t) + R.total (R.selectPP Y t) := by
    rw [vnRank_eq_vnDim, opRange_eq_range]
    linarith
  rw [he']
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  refine L.add_mem (L.sub_mem (hl o (finiteOrderGroup_le_rankGroup _
    (natCast_mem_finiteOrderGroup _))) ?_) ?_
  · refine L.sum_mem fun a _ => ?_
    obtain ⟨v, hv⟩ := ha a
    have hm' := rankGroup_le_of_embedding _ (Subgroup.inclusion_injective hv)
    exact hl v (hm' (((PPSubspace.selection_mem (W a) t).isPP (hc a) hp).dim_mem_rankGroup))
  · exact L.sum_mem fun b _ =>
      hl (R.r b) (((PPSubspace.selection_mem (Y b) t).isPP (hr b) hp).dim_mem_rankGroup)

theorem rankGroup_le_of_edgeSelection (k : Subfield ℂ) : rankGroup k G ≤ L := by
  classical
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  let B := A.map (toComplex k)
  have h := incident_rank_mem hs hd L hl (isIncidence_linearMatrix T o B)
  rw [vnRank_linearMatrix] at h
  change vnRank B ∈ L
  simpa only [add_sub_cancel_right] using L.sub_mem h (hl o (finiteOrderGroup_le_rankGroup _
    (natCast_mem_finiteOrderGroup (Fintype.card (LinearAux T o B)))))

omit hl in
theorem rankGroup_eq_of_edgeSelection :
    rankGroup ⊤ G = ⨆ v, rankGroup ⊤ (T.stab v) := by
  exact le_antisymm (rankGroup_le_of_edgeSelection hs hd _
    (fun v => le_iSup (fun x => rankGroup ⊤ (T.stab x)) v) _)
    (iSup_le fun v => rankGroup_subgroup_le _ _)

omit hl hd in
theorem rankGroup_eq_of_vertex_lcm
    (h : ∀ v, ∃ d, IsLcmFiniteSubgroupOrders (T.stab v) d ∧ RankDenominator (T.stab v) d)
    (k : Subfield ℂ) : rankGroup k G = finiteOrderGroup G := by
  have hd' : ∀ v, ∃ d, 0 < d ∧ RankDenominator (T.stab v) d := by
    intro v
    obtain ⟨d, hv, hr⟩ := h v
    exact ⟨d, hv.1, hr⟩
  refine le_antisymm (rankGroup_le_of_edgeSelection hs hd' _ ?_ k)
    (finiteOrderGroup_le_rankGroup _)
  intro v
  obtain ⟨d, hv, hr⟩ := h v
  rw [hr.rankGroup_eq hv, ← finiteOrderGroup_eq_zmultiples hv]
  exact finiteOrderGroup_mono _

end TreeAction

end B0194
