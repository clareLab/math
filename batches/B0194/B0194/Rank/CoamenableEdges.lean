module

public import B0194.Rank.CoamenableSelection
public import B0194.Rank.FiniteIndexSelection
public import B0194.Rank.IncidentStabilizer
public import B0194.Rank.SelectedMinimum

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {d : ℕ}

def SelectionPreserved (H : Subgroup G) : Prop :=
  ∀ (K : Type u) [Group K] (i : K →* G) (hi : Function.Injective i), i.range = H →
    ∀ (ι : Type u) [Fintype ι] (X : InvariantSubspace ι K) (s : ℝ),
      selection (induced hi X) s = induced hi (selection X s)

theorem selectionPreserved_of_finiteIndex {H : Subgroup G} [H.FiniteIndex] :
    SelectionPreserved H := by
  intro K _ i hi he ι _ X s
  have : i.range.FiniteIndex := he.symm ▸ (inferInstance : H.FiniteIndex)
  exact selection_induced_finiteIndex hi X s

theorem selectionPreserved_of_finite {H : Subgroup G} [Finite H] :
    SelectionPreserved H := by
  intro K _ i hi he ι _ X s
  have : Finite i.range := he.symm ▸ (inferInstance : Finite H)
  have : Finite K := Finite.of_injective i.rangeRestrict
    (fun _ _ h => hi (congrArg Subtype.val h))
  exact selection_induced_of_isPP hi (isPP_of_finite X) s

theorem selectionPreserved_of_normal {H : Subgroup G} [H.Normal] (hh : IsCoamenable H) :
    SelectionPreserved H := by
  intro K _ i hi he ι _ X s
  have : i.range.Normal := he.symm ▸ (inferInstance : H.Normal)
  exact selection_induced_coamenable hi (he.symm ▸ hh) X s

namespace TreeAction

variable {ρ ε : Type u} {κ : Type} {row : ρ → T.V} {loc : κ → T.V}
  {edge : ε → T.V × T.V} (C : OrbitCoordinates G (T.position loc edge))
  (R : OrbitCoordinates G row)
  (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))

include hs

theorem mapsTo_selection_of_incidence [Fintype ρ] [Fintype κ] [Fintype ε]
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hm : T.IsIncidenceOperator row loc edge (convolveCLM M))
    {W : C.Family} {Y : R.Family} (h : C.MapsTo R (convolveCLM M) W Y) (t : ℝ) :
    C.MapsTo R (convolveCLM M) (C.selectPP W t) (R.selectPP Y t) := by
  intro a b v hv
  by_cases hn : C.block R (convolveCLM M) a b v = 0
  · rw [hn]
    exact fun _ _ => (R.selectPP Y t b).1.zero_mem
  have he := hm.incidentPosition_of_block C R a b v hn
  have hp : SelectionPreserved (C.inclusion a v hv).range := by
    rcases inclusion_range_of_incidentPosition C R a b v hv he with ht | ⟨w, hw, ht⟩
    · rw [ht]
      exact selectionPreserved_of_finiteIndex
    · rw [ht]
      exact hs _ _ hw
  obtain ⟨A, hA⟩ := C.exists_block_matrix R M a b v
  have hl := h a b v hv
  rw [hA] at hl
  unfold OrbitCoordinates.selectPP
  rw [← hp _ _ (C.inclusion_injective a v hv) rfl _ (W a) t, hA]
  exact matrix_selection A (W := induced (C.inclusion_injective a v hv) (W a)) (V := Y b) hl t

theorem rankDenominator_iff_of_edgeSelection (hp : 0 < d) :
    RankDenominator G d ↔ ∀ v, RankDenominator (T.stab v) d := by
  refine ⟨fun hG x => hG.comap _ (T.stab x).subtype_injective, fun hd => ?_⟩
  apply (rankDenominator_iff_incidence T).mpr
  intro ρ ε κ _ _ _ row loc edge M hm
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc : ∀ a, RankDenominator (C.H a) d := by
    intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    exact hm.position_denominator hd i
  have hr : ∀ b, RankDenominator (R.H b) d := fun b => hd (R.r b)
  have ho := hm.isIncidenceOperator
  obtain ⟨W, Y, h, he⟩ := ho.attainsMinimum C R
  obtain ⟨t, ht⟩ := C.exists_selected_minimum R hp hc hr W Y
  have hl := C.rank_le R _ (convolveCLM_commutes M) ho.respectsStabilizers
    (mapsTo_selection_of_incidence C R hs ho h t)
  have he' : vnRank M =
      (Fintype.card (κ ⊕ ε) : ℝ) - C.total (C.selectPP W t) + R.total (R.selectPP Y t) := by
    rw [vnRank_eq_vnDim, opRange_eq_range]
    linarith
  obtain ⟨x, hx⟩ := C.total_denominator W hp hc t
  obtain ⟨y, hy⟩ := R.total_denominator Y hp hr t
  refine ⟨(d : ℤ) * Fintype.card (κ ⊕ ε) - x + y, ?_⟩
  rw [he', mul_add, mul_sub, hx, hy]
  push_cast
  rfl

omit hs in
theorem rankDenominator_iff_of_coamenableEdges
    (h : ∀ x y, T.graph.Adj x y →
      let H := (T.stab y).subgroupOf (T.stab x)
      Finite H ∨ H.FiniteIndex ∨ (H.Normal ∧ IsCoamenable H)) (hp : 0 < d) :
    RankDenominator G d ↔ ∀ v, RankDenominator (T.stab v) d := by
  apply rankDenominator_iff_of_edgeSelection _ hp
  intro x y he
  rcases h x y he with hf | hi | ⟨hn, hc⟩
  · exact selectionPreserved_of_finite
  · exact selectionPreserved_of_finiteIndex
  · exact selectionPreserved_of_normal hc

end TreeAction

end B0194
