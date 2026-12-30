module

public import B0194.Rank.IntegralSelection
public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

universe u

variable {G Q : Type u} [Group G] [Group Q] {K : Subgroup G}

theorem integralTransfersOver_treeClosed :
    TreeClosed.{u} (fun Q _ => IntegralTransfersOver Q) := by
  intro Q _ T h G _ p K hp
  let U := T.comap p
  have hk (v : U.V) : K ≤ U.stab v := by
    intro g hg
    change p g ∈ T.stab v
    rw [show p g = 1 from hp.le hg]
    exact Subgroup.one_mem _
  have hv (v : U.V) : IntegralRanks (U.stab v) ∧ RankTransfer (K.comap (U.stab v).subtype) :=
    h v _ _ _ (hp.restrict (T.stab v))
  have hs : ∀ x y, U.graph.Adj x y →
      SelectionPreserved ((U.stab y).subgroupOf (U.stab x)) := by
    intro x y _ F _ i hi he ι _ W t
    have ha : K.comap (U.stab x).subtype ≤ i.range := by
      rw [he]
      exact fun _ hx => hk y hx
    exact IntegralExtension.selection hi (h x) (hp.restrict (T.stab x)) ha W t
  refine ⟨?_, ?_, ?_⟩
  · have hd := (TreeAction.rankDenominator_iff_of_edgeSelection (T := U) hs zero_lt_one).mpr
      (fun v => (hv v).1.denominator)
    exact fun m n A => by simpa using hd m n A
  · intro r hd ha m n A
    exact le_antisymm (TreeAction.rank_le_of_agreesOnSubgroup hs r
      (fun v => RankTransfer.agrees hd ha (hv v).2) A) (hd _ _ A)
  · intro d π ht
    refine TreeAction.twists_of_relative π hk (fun v => RankTransfer.restrict ht (hv v).2) ?_ hs
    intro v F _ i hi he hh hiπ ι _ W t
    exact IntegralExtension.twistedSelection hi (h v) (hp.restrict (T.stab v)) he hh hiπ W t

theorem ClassQ.integralTransfersOver (h : ClassQ Q) : IntegralTransfersOver Q :=
  h (fun H _ => IntegralTransfersOver H)
    (fun _ _ _ _ e he => he.comap (i := e.symm.toMonoidHom) e.symm.injective)
    (fun H _ _ => integralTransfersOver_subsingleton H)
    (fun _ _ L he => he.comap L.subtype_injective)
    integralTransfersOver_unionClosed integralTransfersOver_treeClosed
    integralTransfersOver_extensionClosed

theorem ClassQ.integralRanks_ker_iff (h : ClassQ Q) (p : G →* Q) :
    IntegralRanks G ↔ IntegralRanks p.ker :=
  ⟨integralRanks_subgroupClosed G p.ker, fun hi =>
    (h.integralTransfersOver _ _ _ (IntegralExtension.ker p hi)).1⟩

theorem ClassQ.rankTransfer [K.Normal] (h : ClassQ (G ⧸ K)) (hi : IntegralRanks K) :
    RankTransfer K := by
  have hk : IntegralRanks (QuotientGroup.mk' K).ker := by rwa [QuotientGroup.ker_mk']
  have ht := (h.integralTransfersOver _ _ _
    (IntegralExtension.ker (QuotientGroup.mk' K) hk)).2
  rwa [QuotientGroup.ker_mk'] at ht

theorem ClassQ.quotientAtiyah [K.Normal] (h : ClassQ (G ⧸ K)) (hi : IntegralRanks K) :
    IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧ RelativelyMaximal ⊤ G K := by
  have hg : IntegralRanks G := by
    apply (h.integralRanks_ker_iff (QuotientGroup.mk' K)).mpr
    rwa [QuotientGroup.ker_mk']
  exact ⟨hg, hg.centerValuedAtiyah, (h.rankTransfer hi).relativelyMaximal⟩

theorem ClassQ.rankConvergence_iff {F I : Type*} [Group F]
    {H : I → Type*} [∀ j, Group (H j)] {l : Filter I} {q : F →* G} {p : ∀ j, F →* H j}
    (h : ClassQ Q) (f : G →* Q) (hi : IntegralRanks f.ker) (hc : MarkedConvergence q p l) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (f.ker.comap q).subtype)
      (fun j => (p j).comp (f.ker.comap q).subtype) l := by
  refine ⟨fun hh => hh.subgroup _, fun hh => ?_⟩
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro x
    filter_upwards [hc x] with j hj
    exact hj.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  let g := f.comp q.range.subtype
  have hg : IntegralRanks g.ker := hi.comap_subtype q.range
  have ht := (h.integralTransfersOver _ _ _ (IntegralExtension.ker g hg)).2
  have hp : ConvergesInRank q.rangeRestrict p l := by
    apply (ht.rankConvergence_iff he q.rangeRestrict_surjective).mpr
    intro m n A
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hh m n A
  intro m n A
  rw [← vnRank_rangeRestrict]
  exact hp m n A

theorem transferTwist : Statements.TransferTwist.{u} := by
  intro G _ d π h
  suffices Twists π from ⟨this, bettiTwists_of_twists π this⟩
  rcases h with ⟨H, hc, ht⟩ | ⟨L, hn, ht, hq⟩ | ha | hb | hl
  · exact twists_of_isCoamenable π H hc ht
  · rcases hq with hb | ⟨_, hi, hq⟩
    · exact hb.rankTransfer.twists π ht
    exact (hq.rankTransfer hi).twists π ht
  · exact twists_of_isAmenable_range π ha
  · exact twists_of_classB_range π hb
  · exact hl.twistPreimages.twists π

end B0194
