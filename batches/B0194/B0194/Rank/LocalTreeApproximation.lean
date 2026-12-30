module

public import B0194.Rank.TreeApproximation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

universe u

variable {G H : Type u} [Group G] [Group H]

theorem local_virtuallyLocallyIndicable_of_injective
    (h : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)
    {i : H →* G} (hi : Function.Injective i) (S : Finset H) :
    ∃ L : Subgroup H, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L := by
  classical
  obtain ⟨L, hl, hv⟩ := h (S.image i)
  exact ⟨L.comap i, fun g hg => hl _ (Finset.mem_image_of_mem i hg),
    hv.of_injective (comapInclusion_injective hi L)⟩

theorem maximal_vnRank_of_local
    (h : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) := by
  intro p hp m n A
  obtain ⟨L, hl, B, rfl⟩ := exists_subgroup_matrix (fun L => VirtuallyLocallyIndicable L) h A
  change _ = vnRank _
  rw [vnRank_map_subtype]
  refine maximal_vnRank (hl.isMaximalRank ⊤) (p.comap (mapDomainRingHom ℂ L.subtype)) ?_ m n B
  intro r s C
  change vnRank C ≤ _
  rw [← vnRank_map_hom L.subtype_injective C]
  exact hp _ _ _

namespace TreeAction

variable {T : TreeAction G}
  (h : ∀ v, ∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
    (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)

include h

theorem maximal_vnRank_of_local_stabilizers :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) :=
  maximal_vnRank_of_selection (T := T) (selectionPreserved_of_local (fun v => Or.inl (h v)))
    (fun v => maximal_vnRank_of_local (h v))

theorem subgroup_maximal_vnRank_of_local_stabilizers (L : Subgroup G) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ L) m n) => vnRank A) := by
  apply maximal_vnRank_of_local_stabilizers (T := T.comap L.subtype)
  intro v
  exact local_virtuallyLocallyIndicable_of_injective (h v)
    (comapInclusion_injective L.subtype_injective (T.stab v))

theorem tendsto_vnRank_of_local_stabilizers
    {F I : Type*} [Group F] {Q : I → Type*} [∀ i, Group (Q i)]
    {q : F →* G} {p : ∀ i, F →* Q i} {l : Filter I} (hc : MarkedConvergence q p l)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Tendsto (fun i => vnRank (A.map (mapDomain (p i)))) l
      (𝓝 (vnRank (A.map (mapDomain q)))) := by
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro g
    filter_upwards [hc g] with i hi
    exact hi.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective
    (subgroup_maximal_vnRank_of_local_stabilizers h q.range) A

end TreeAction

end B0194
