module

public import B0194.Rank.MaximalPreimages

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

theorem ClassT.selection (h : ClassT G) : SelectionInduction G :=
  h.toClassL.maximalPreimages.selection

theorem strongAtiyahClassT : Statements.StrongAtiyahClassT.{u} := by
  apply strongAtiyahClassT_iff_treeClosed.mpr
  intro d G _ T h
  refine ⟨classT_treeClosed G T (fun v => (h v).1), fun hd => ?_⟩
  exact rankDenominator_of_selection T hd.1
    (fun v => (h v).2 (hd.comap _ (T.stab v).subtype_injective))
    (fun v => (h v).1.selection)

theorem ClassT.denominator (h : ClassT G) {d : ℕ} (hd : CommonMultiple G d) :
    RankDenominator G d :=
  rankDenominator_of_strongAtiyahClassT strongAtiyahClassT h hd

theorem ClassT.center (h : ClassT G) {d : ℕ} (hd : CommonMultiple G d) :
    CenterValuedAtiyah ⊤ G := by
  let P : GroupClass.{u} :=
    fun H _ => ClassT H ∧ (CommonMultiple H d → CenterValuedAtiyah ⊤ H)
  have hi : IsoClosed P := by
    intro H K _ _ e hH
    exact ⟨classT_isoClosed H K e hH.1, fun hK => centerValuedAtiyah_isoClosed ⊤ H K e
      (hH.2 (hK.comap e.toMonoidHom e.injective))⟩
  have hf (H : Type u) [Group H] (hH : Finite H) : P H := by
    refine ⟨?_, fun _ => discreteCenterRanks_finite.1⟩
    intro Q _ hQ _ _
    exact hQ H hH
  have hu : UnionClosed P := by
    intro H _ S hs hc hp
    refine ⟨classT_unionClosed H S hs hc fun K hK => (hp K hK).1, fun hh => ?_⟩
    exact centerValuedAtiyah_unionClosed ⊤ H S hs hc fun K hK =>
      (hp K hK).2 (hh.comap K.subtype K.subtype_injective)
  have ht : TreeClosed P := by
    intro H _ T hv
    refine ⟨classT_treeClosed H T (fun v => (hv v).1), fun hh => ?_⟩
    have hc (v : T.V) := hh.comap _ (T.stab v).subtype_injective
    refine TreeAction.centerValuedAtiyah_of_edgeSelection (T := T) ?_
      (fun v => ⟨d, hh.1, (hv v).1.denominator (hc v)⟩) (fun v => (hv v).2 (hc v))
    intro x y _ K _ i h' _ ι _ W t
    exact (hv x).1.selection K i h' ι W t
  exact (h P hi hf hu ht).2 hd

theorem ClassL.markedApproximation (h : ClassL G) {r : ℕ} (q : FreeGroup (Fin r) →* G) :
    MarkedApproximation q := by
  intro N _ hN m n A
  have he : MarkedConvergence q.rangeRestrict (fun j => QuotientGroup.mk' (N j))
      Filter.atTop := by
    intro g
    filter_upwards [hN g] with j hj
    exact (QuotientGroup.eq_one_iff g).trans (hj.trans
      ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩)
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective
    (h.maximalPreimages.of_injective q.range.subtype_injective).maximal A

end B0194
