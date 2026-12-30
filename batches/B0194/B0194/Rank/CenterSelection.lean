module

public import B0194.Rank.CenterMinimum
public import B0194.Rank.VirtuallyIndicableVertices

@[expose] public noncomputable section

namespace B0194.TreeAction

open InvariantSubspace
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))
  (hd : ∀ v, ∃ d, 0 < d ∧ RankDenominator (T.stab v) d)
  (L : AddSubgroup (L2 G)) (h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L)
  (hl : ∀ v, ContainsCenterRanks L (T.stab v))

include hs hd h1 hl

theorem incident_centerRank_mem {ρ ε : Type u} {κ : Type} [Fintype ρ] [Fintype ε] [Fintype κ]
    {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (hm : IsIncidence T row loc edge M) :
    centerRank M ∈ L := by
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
  have hmap := mapsTo_selection_of_incidence C R hs ho h t
  have hu := C.rank_le R _ (convolveCLM_commutes M) ho.respectsStabilizers hmap
  have he' : vnDim (convolveCLM M).range =
      (Fintype.card (κ ⊕ ε) : ℝ) - C.total (C.selectPP W t) + R.total (R.selectPP Y t) := by
    linarith
  rw [C.total_eq, R.total_eq] at he'
  have he'' := centerDim_of_minimum _ (convolveCLM_commutes M) _ _
    (C.assemble_mapsTo R _ (convolveCLM_commutes M) ho.respectsStabilizers hmap) he'
  change centerDim (convolveCLM M).range ∈ L
  rw [he'']
  refine L.add_mem (L.sub_mem (L.nsmul_mem h1 _) ?_) ?_
  · refine C.centerDim_assemble _ h1 ?_ (fun a =>
      (PPSubspace.selection_mem (W a) t).isPP (hc a) hp)
    intro a
    obtain ⟨v, hv⟩ := ha a
    exact (hl v).mono hv
  · exact R.centerDim_assemble _ h1 (fun b => hl (R.r b))
      (fun b => (PPSubspace.selection_mem (Y b) t).isPP (hr b) hp)

theorem centerRank_mem_of_edgeSelection {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    centerRank A ∈ L := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := incident_centerRank_mem hs hd L h1 hl (isIncidence_linearMatrix T o A)
  rw [centerRank_linearMatrix] at h
  simpa only [add_sub_cancel_right] using L.sub_mem h
    (L.nsmul_mem h1 (Fintype.card (LinearAux T o A)))

omit h1 hl in
theorem centerValuedAtiyah_of_edgeSelection
    (hv : ∀ v, CenterValuedAtiyah ⊤ (T.stab v)) : CenterValuedAtiyah ⊤ G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  exact centerRank_mem_of_edgeSelection hs hd _ (centerTrace_one_mem ⊤)
    (fun v _ _ B => induceCenter_mem _ ((hv v).centerRank_mem B)) _

omit hs hd h1 hl in
theorem centerValuedAtiyah_of_coamenableEdges
    (h : ∀ v, CenterValuedAtiyah ⊤ (T.stab v) ∧
      ((∃ K : Subgroup (T.stab v), K.FiniteIndex ∧ IsAmenable K ∧ LocallyIndicable K) ∨
      ((∃ d, 0 < d ∧ RankDenominator (T.stab v) d) ∧
        ∀ w, T.graph.Adj v w →
          let H := (T.stab w).subgroupOf (T.stab v)
          Finite H ∨ H.FiniteIndex ∨ (H.Normal ∧ IsCoamenable H)))) :
    CenterValuedAtiyah ⊤ G := by
  refine centerValuedAtiyah_of_edgeSelection (T := T) ?_ ?_ (fun v => (h v).1)
  · intro x y he
    rcases (h x).2 with ha | ⟨_, hh⟩
    · exact selectionPreserved_of_virtuallyIndicable ha _
    · exact selectionPreserved_of_edge (hh y he)
  · intro v
    rcases (h v).2 with ha | ⟨hh, _⟩
    · exact exists_rankDenominator_of_virtuallyIndicable ha
    · exact hh

end B0194.TreeAction
