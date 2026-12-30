module

public import B0194.Rank.IteratedSelection
public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u

variable {G : Type u} [Group G]

theorem integralPreimageRanks_unionClosed :
    UnionClosed.{u} (fun G _ => IntegralPreimageRanks G) := by
  intro G _ S hs hc h F _ p hp
  classical
  have hl (s : Finset F) : ∃ L : Subgroup F, (∀ g ∈ s, g ∈ L) ∧ IntegralPreimageRanks L := by
    obtain ⟨L, hL, he⟩ := finite_subset_of_directed_cover S hs hc (s.image p)
    exact ⟨L.comap p, fun g hg => he _ (Finset.mem_image_of_mem p hg),
      (h L hL).comap (hp.restrict L)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m n A
    obtain ⟨L, hr, B, rfl⟩ := exists_subgroup_matrix (fun L => IntegralPreimageRanks L) hl A
    rw [vnRank_map_subtype]
    exact hr.self_of_id.1 m n B
  · intro r hd m n A
    obtain ⟨L, hr, B, rfl⟩ := exists_subgroup_matrix (fun L => IntegralPreimageRanks L) hl A
    change _ = vnRank _
    rw [vnRank_map_subtype]
    refine hr.self_of_id.2.1 (r.comap (mapDomainRingHom ℂ L.subtype)) ?_ m n B
    intro a b C
    change vnRank C ≤ _
    rw [← vnRank_map_hom L.subtype_injective C]
    exact hd _ _ _
  intro d π
  apply twists_of_local
  intro s
  obtain ⟨L, hL, hr⟩ := hl s
  exact ⟨L, hL, hr.self_of_id.2.2 d _⟩

theorem RankTransfer.maximal {K : Subgroup G} (h : RankTransfer K)
    (hk : MaximalComplexRank K) : MaximalComplexRank G := by
  intro r hd
  refine h.rank_eq r hd ?_
  refine hk (r.comap (mapDomainRingHom ℂ K.subtype)) ?_
  intro m n A
  change vnRank A ≤ _
  rw [← vnRank_map_hom K.subtype_injective A]
  exact hd _ _ _

theorem integralPreimageRanks_extensionClosed :
    ExtensionClosed.{u} (fun G _ => LocallyIndicable G)
      (fun G _ => IntegralPreimageRanks G) := by
  intro G _ K _ h hl F _ p hp
  let f := (QuotientGroup.mk' K).comp p
  have he : f.ker = K.comap p := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hk : IntegralPreimageRanks f.ker := by
    rw [he]
    exact h.comap (hp.restrict K)
  obtain ⟨hi, hm, ht⟩ := hk.self_of_id
  have hr := hl.rankTransfer f hi
  exact ⟨hl.integralRanks_of_kernel f hi, hr.maximal hm, fun d π => hr.twists π (ht d _)⟩

theorem ClassC.integralPreimageRanks (h : ClassC G) : IntegralPreimageRanks G := by
  refine h (fun H _ => IntegralPreimageRanks H) ?_ ?_ ?_ integralPreimageRanks_unionClosed
    integralPreimageRanks_treeClosed integralPreimageRanks_extensionClosed
  · intro F H _ _ e hf
    exact hf.comap (IntegralPreimages.of_injective (p := e.symm.toMonoidHom) e.symm.injective)
  · intro H _ _ hv hi
    exact integralPreimageRanks_of_twistPreimages hi
      ⟨hv.maximalPreimages, fun F _ f hk _ π =>
        (VirtuallyLocallyIndicable.of_kernel f hk hv).twists π⟩
  intro H _ L hh
  exact hh.comap (IntegralPreimages.of_injective L.subtype_injective)

theorem iteratedClassAtiyah : Statements.IteratedClassAtiyah.{u} :=
  fun _ _ h => ⟨h.isTorsionFree, h.integralPreimageRanks.self_of_id.1⟩

theorem ClassC.rank_properties (h : ClassC G) :
    (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧ MaximalComplexRank G ∧
      ∀ d : ℕ, ∀ π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists π ∧ BettiTwists π := by
  obtain ⟨hi, hm, ht⟩ := h.integralPreimageRanks.self_of_id
  exact ⟨hi.centerValuedAtiyah, hm, fun d π => ⟨ht d π, bettiTwists_of_twists π (ht d π)⟩⟩

end B0194
