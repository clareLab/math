module

public import B0194.Rank.IteratedClass
public import B0194.Rank.IntegralQuotientTree
public import B0194.Rank.CommutingActions
public import B0194.Rank.TracialTransfer

@[expose] public noncomputable section

namespace B0194

open Filter

universe u v w z

variable {G H : Type u} [Group G] [Group H] {F : Type v} [Group F]
  {I : Type w} {l : Filter I} {q : F →* G}

theorem ClassQ.maximalComplexRank_of_kernel (hh : ClassQ H) (f : G →* H)
    (hi : IntegralRanks f.ker) (hm : MaximalComplexRank f.ker) : MaximalComplexRank G :=
  (hh.integralTransfersOver _ _ _ (IntegralExtension.ker f hi)).2.maximal hm

theorem ClassC.maximalComplexRank_comap (h : ClassC G) {L : Type u} [Group L]
    {i : L →* G} (hi : Function.Injective i) : MaximalComplexRank L :=
  (h.integralPreimageRanks.comap (IntegralPreimages.of_injective hi)).self_of_id.2.1

theorem ClassQ.maximalComplexRank_subgroup (hh : ClassQ H) (f : G →* H) (hk : ClassC f.ker)
    (K : Subgroup G) : MaximalComplexRank K := by
  let g := f.comp K.subtype
  have hi : Function.Injective (comapInclusion K.subtype f.ker) :=
    comapInclusion_injective K.subtype_injective f.ker
  exact hh.maximalComplexRank_of_kernel g
    (hk.integralPreimageRanks.self_of_id.1.of_injective hi) (hk.maximalComplexRank_comap hi)

theorem MarkedConvergence.converges_of_maximal {Q : I → Type z} [∀ j, Group (Q j)]
    {p : ∀ j, F →* Q j} (h : MarkedConvergence q p l) (hm : MaximalComplexRank q.range) :
    ConvergesInRank q p l := by
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro x
    filter_upwards [h x] with j hj
    exact hj.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  intro m n A
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective hm A

open TracialRepresentation in
theorem TracialRepresentation.Approximates.converges_of_maximal
    {Y : I → TracialRepresentation.{z} F} (h : Approximates q Y l)
    (hm : MaximalComplexRank q.range) : Converges q Y l := by
  intro m n A
  rw [← vnRank_rangeRestrict, Filter.tendsto_iff_ultrafilter]
  intro ω hw
  obtain ⟨r, hd, hr⟩ := h.rangeRestrict.limit_rank q.rangeRestrict_surjective hw
  have ht := hr m n A
  rw [hm r hd] at ht
  exact ht

theorem approximation_of_maximal_range (hm : MaximalComplexRank q.range) :
    (∀ (Q : I → Type z) [∀ j, Group (Q j)] (p : ∀ j, F →* Q j),
      MarkedConvergence q p l → ConvergesInRank q p l) ∧
    (∀ X : I → CommutingActions.{z} F, CommutingActions.Approximates q X l →
      CommutingActions.Converges q X l) ∧
    ∀ Y : I → TracialRepresentation.{z} F, TracialRepresentation.Approximates q Y l →
      TracialRepresentation.Converges q Y l := by
  refine ⟨fun _ _ _ h => h.converges_of_maximal hm, ?_, fun _ h => h.converges_of_maximal hm⟩
  exact fun _ h => CommutingActions.converges_iff.mpr (h.biset.converges_of_maximal hm)

theorem ClassQ.approximation (hh : ClassQ H) (f : G →* H) (hk : ClassC f.ker)
    (q : F →* G) (l : Filter I) :
    (∀ (Q : I → Type z) [∀ j, Group (Q j)] (p : ∀ j, F →* Q j),
      MarkedConvergence q p l → ConvergesInRank q p l) ∧
    (∀ X : I → CommutingActions.{z} F, CommutingActions.Approximates q X l →
      CommutingActions.Converges q X l) ∧
    ∀ Y : I → TracialRepresentation.{z} F, TracialRepresentation.Approximates q Y l →
      TracialRepresentation.Converges q Y l :=
  approximation_of_maximal_range (hh.maximalComplexRank_subgroup f hk q.range)

end B0194
