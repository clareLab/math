module

public import B0194.Rank.TreeRankComparison
public import B0194.Rank.VirtualTreeRanks
public import B0194.Rank.IndicableApproximation

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G H : Type u} [Group G] [Group H]

theorem VirtuallyLocallyIndicable.of_injective (h : VirtuallyLocallyIndicable G)
    {i : H →* G} (hi : Function.Injective i) : VirtuallyLocallyIndicable H := by
  obtain ⟨L, _, hl⟩ := h
  exact ⟨L.comap i, inferInstance, locallyIndicable_of_injective (comapInclusion i L)
    (comapInclusion_injective hi L) hl⟩

namespace TreeAction

variable {T : TreeAction G}

theorem maximal_vnRank_of_selection
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))
    (hv : ∀ v, IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n) => vnRank A)) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) := by
  intro p h m n A
  have hp (v) : AgreesOnSubgroup p (T.stab v) := by
    refine hv v (p.comap (MonoidAlgebra.mapDomainRingHom ℂ (T.stab v).subtype)) ?_
    intro r s B
    change vnRank B ≤ _
    rw [← vnRank_map_hom (T.stab v).subtype_injective B]
    exact h _ _ _
  exact le_antisymm (rank_le_of_agreesOnSubgroup hs p hp A) (h m n A)

theorem maximal_vnRank_of_virtual (h : ∀ v, VirtuallyLocallyIndicable (T.stab v)) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) :=
  maximal_vnRank_of_selection (selectionPreserved_of_virtual h)
    (fun v => maximal_vnRank ((h v).isMaximalRank ⊤))

theorem maximal_vnRank_of_virtual_subgroup (h : ∀ v, VirtuallyLocallyIndicable (T.stab v))
    (L : Subgroup G) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ L) m n) => vnRank A) := by
  apply maximal_vnRank_of_virtual (T := T.comap L.subtype)
  intro v
  change VirtuallyLocallyIndicable ((T.stab v).comap L.subtype)
  exact (h v).of_injective (comapInclusion_injective L.subtype_injective _)

theorem tendsto_vnRank_of_virtual (h : ∀ v, VirtuallyLocallyIndicable (T.stab v))
    {F I : Type*} [Group F] {Q : I → Type*} [∀ i, Group (Q i)]
    {q : F →* G} {p : ∀ i, F →* Q i} {l : Filter I} (hc : MarkedConvergence q p l)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Tendsto (fun i => vnRank (A.map (MonoidAlgebra.mapDomain (p i)))) l
      (𝓝 (vnRank (A.map (MonoidAlgebra.mapDomain q)))) := by
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro g
    filter_upwards [hc g] with i hi
    exact hi.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective
    (maximal_vnRank_of_virtual_subgroup h q.range) A

theorem markedApproximation_of_virtual (h : ∀ v, VirtuallyLocallyIndicable (T.stab v))
    {r : ℕ} (q : FreeGroup (Fin r) →* G) : MarkedApproximation q := by
  intro N _ hN m n A
  have he : MarkedConvergence q (fun i => QuotientGroup.mk' (N i)) atTop := by
    intro g
    filter_upwards [hN g] with i hi
    exact (QuotientGroup.eq_one_iff g).trans hi
  exact tendsto_vnRank_of_virtual h he A

end TreeAction

end B0194
