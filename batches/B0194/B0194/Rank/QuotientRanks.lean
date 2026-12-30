module

public import B0194.Rank.FinitePreimages
public import B0194.Rank.ClassTCenter
public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

universe u

variable {G Q : Type u} [Group G] [Group Q] {d : ℕ}

theorem ClassT.rankDenominator_iff (h : ClassT Q) (p : G →* Q) (hd : 0 < d) :
    RankDenominator G d ↔ ∀ L : Subgroup Q, Finite L → RankDenominator (L.comap p) d := by
  refine ⟨fun hg L _ => hg.comap _ (L.comap p).subtype_injective, ?_⟩
  refine h.finitePreimages (P := fun H _ => RankDenominator H d)
    (rankDenominator_isoClosed d) (rankDenominator_unionClosed d) ?_ G p
  intro F _ T hs
  exact (TreeAction.rankDenominator_iff_of_edgeSelection (T := T) hs hd).mpr

theorem ClassT.center_of_finitePreimages (h : ClassT Q) (p : G →* Q) (hd : 0 < d)
    (hr : ∀ L : Subgroup Q, Finite L → RankDenominator (L.comap p) d)
    (hc : ∀ L : Subgroup Q, Finite L → CenterValuedAtiyah ⊤ (L.comap p)) :
    CenterValuedAtiyah ⊤ G := by
  let P : GroupClass.{u} := fun H _ => RankDenominator H d ∧ CenterValuedAtiyah ⊤ H
  have hi : IsoClosed P := by
    intro V W _ _ e hv
    exact ⟨rankDenominator_isoClosed d V W e hv.1, centerValuedAtiyah_isoClosed ⊤ V W e hv.2⟩
  have hu : UnionClosed P := by
    intro V _ S hs hv hh
    exact ⟨rankDenominator_unionClosed d V S hs hv fun L hl => (hh L hl).1,
      centerValuedAtiyah_unionClosed ⊤ V S hs hv fun L hl => (hh L hl).2⟩
  suffices P G from this.2
  refine h.finitePreimages hi hu ?_ G p fun L hl => ⟨hr L hl, hc L hl⟩
  intro F _ T hs hv
  exact ⟨(TreeAction.rankDenominator_iff_of_edgeSelection (T := T) hs hd).mpr
    (fun v => (hv v).1), TreeAction.centerValuedAtiyah_of_edgeSelection (T := T) hs
      (fun v => ⟨d, hd, (hv v).1⟩) (fun v => (hv v).2)⟩

theorem IsTorsionFree.comap_eq_ker (ht : IsTorsionFree Q) (p : G →* Q)
    (L : Subgroup Q) [Finite L] : L.comap p = p.ker := by
  ext g
  change p g ∈ L ↔ p g = 1
  refine ⟨fun hg => ?_, fun he => he.symm ▸ L.one_mem⟩
  let x : L := ⟨p g, hg⟩
  have hx : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card L, Nat.card_pos, pow_card_eq_one'⟩
  exact ht _ (isOfFinOrder_map L.subtype hx)

theorem ClassT.rankDenominator_ker_iff (h : ClassT Q) (ht : IsTorsionFree Q)
    (p : G →* Q) (hd : 0 < d) : RankDenominator G d ↔ RankDenominator p.ker d := by
  refine ⟨fun hg => hg.comap _ p.ker.subtype_injective, fun hk => ?_⟩
  apply (h.rankDenominator_iff p hd).mpr
  intro L hL
  rwa [ht.comap_eq_ker p L]

theorem ClassT.integralRanks_ker_iff (h : ClassT Q) (ht : IsTorsionFree Q)
    (p : G →* Q) : IntegralRanks G ↔ IntegralRanks p.ker := by
  refine ⟨integralRanks_subgroupClosed G p.ker, fun hk => ?_⟩
  have hd := (h.rankDenominator_ker_iff ht p zero_lt_one).mpr hk.denominator
  exact fun m n A => by simpa using hd m n A

theorem ClassT.center_of_kernel (h : ClassT Q) (ht : IsTorsionFree Q)
    (p : G →* Q) (hd : 0 < d) (hr : RankDenominator p.ker d)
    (hc : CenterValuedAtiyah ⊤ p.ker) : CenterValuedAtiyah ⊤ G := by
  apply h.center_of_finitePreimages p hd
  · intro L hL
    rwa [ht.comap_eq_ker p L]
  · intro L hL
    rwa [ht.comap_eq_ker p L]

theorem ClassT.quotientAtiyah (K : Subgroup G) [K.Normal] (h : ClassT (G ⧸ K))
    (ht : IsTorsionFree (G ⧸ K)) (hk : IsTorsionFree K) (hr : IntegralRanks K) :
    IsTorsionFree G ∧ IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      RelativelyMaximal ⊤ G K ∧ ∀ d : ℕ, ∀ π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ,
        Twists (π.comp K.subtype) → Twists π ∧ BettiTwists π := by
  have hg : IntegralRanks G := by
    apply (h.integralRanks_ker_iff ht (QuotientGroup.mk' K)).mpr
    rwa [QuotientGroup.ker_mk']
  have ha := h.transfersOver _ _ _ (RelativeExtension.ker (QuotientGroup.mk' K))
  rw [QuotientGroup.ker_mk'] at ha
  refine ⟨isTorsionFree_of_extension K hk ht, hg, hg.centerValuedAtiyah, ha.relativelyMaximal, ?_⟩
  intro d π hp
  exact ⟨ha.twists π hp, bettiTwists_of_twists π (ha.twists π hp)⟩

end B0194
