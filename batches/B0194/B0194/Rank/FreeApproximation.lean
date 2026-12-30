module

public import B0194.Rank.FreeSeries

@[expose] public noncomputable section

namespace B0194

open Filter MonoidAlgebra

universe u

variable {F I : Type*} [Group F] {Q : I → Type*} [∀ j, Group (Q j)] {l : Filter I}
  {G H : Type u} [Group G] [Group H] {i : H →* G} {q : F →* G} {p : ∀ j, F →* Q j}

theorem HasFreeSeries.rankConvergence_iff (hs : HasFreeSeries i)
    (h : MarkedConvergence q p l) (hq : Function.Surjective q) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (i.range.comap q).subtype)
      (fun j => (p j).comp (i.range.comap q).subtype) l := by
  refine ⟨fun hc => hc.subgroup _, fun hc m n A => ?_⟩
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have h' : MarkedConvergence q p (ω : Filter I) := fun g => (h g).filter_mono hω
  obtain ⟨r, hd, hr⟩ := h'.exists_rank hq
  have ha := agreesOnSubgroup_of_rankConvergence hq hω r hr i.range hc
  suffices he : r.rank (A.map (mapDomain q)) = vnRank (A.map (mapDomain q)) by
    rw [← he]
    exact hr m n A
  refine hs.rank_eq r hd ?_ _ _ _
  intro a b B
  have hi : Function.Injective i.rangeRestrict := fun _ _ he =>
    hs.injective (congrArg Subtype.val he)
  have he : B.map (mapDomain i) =
      (B.map (mapDomain i.rangeRestrict)).map (mapDomain i.range.subtype) := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.map_apply]
    induction B x y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single g c => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl
  rw [he, ha, vnRank_map_hom hi]

end B0194
