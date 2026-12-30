module

public import B0194.Rank.QuotientRanks

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

theorem ClassT.extensionClosed {P : GroupClass.{u}} (hi : IsoClosed P) (hu : UnionClosed P)
    (ht : TreeClosed P) :
    ExtensionClosed (fun Q _ => ClassT Q ∧ IsTorsionFree Q) P := by
  intro F _ K _ hk hq
  refine hq.1.finitePreimages hi hu (fun V _ T _ => ht V T) F (QuotientGroup.mk' K) ?_
  intro L hL
  rwa [hq.2.comap_eq_ker (QuotientGroup.mk' K) L, QuotientGroup.ker_mk']

theorem ClassT.classQ_of_isTorsionFree (h : ClassT G) (ht : IsTorsionFree G) : ClassQ G := by
  refine h.finitePreimages classQ_isoClosed classQ_unionClosed
    (fun V _ T _ => classQ_treeClosed V T) G (MonoidHom.id G) ?_
  intro L hL
  rw [ht.comap_eq_ker (MonoidHom.id G)]
  exact classQ_of_locallyIndicable _ (locallyIndicable_ker_injective
    (f := MonoidHom.id G) Function.injective_id)

theorem iteratedTreeRanks
    (h : ∀ P : GroupClass.{u}, IsoClosed P →
      (∀ (H : Type u) [Group H], IsTorsionFree H → VirtuallyLocallyIndicable H →
        IntegralRanks H → P H) →
      SubgroupClosed P → UnionClosed P → TreeClosed P →
      ExtensionClosed (fun Q _ => ClassT Q ∧ IsTorsionFree Q) P → P G) :
    IsTorsionFree G ∧ IntegralRanks G ∧ TwistPreimages G := by
  let P : GroupClass.{u} := fun H _ => IsTorsionFree H ∧ IntegralRanks H ∧ TwistPreimages H
  have hi : IsoClosed P := by
    intro V W _ _ e hv
    refine ⟨isTorsionFree_isoClosed V W e hv.1, ?_,
      hv.2.2.comap e.symm.toMonoidHom (locallyIndicable_ker_injective
        (f := e.symm.toMonoidHom) e.symm.injective)⟩
    intro m n A
    rw [← vnRank_map_injective e.symm.toMonoidHom e.symm.injective A]
    exact hv.2.1 m n _
  have hs : SubgroupClosed P := by
    intro V _ L hv
    exact ⟨isTorsionFree_subgroup L hv.1, integralRanks_subgroupClosed V L hv.2.1,
      hv.2.2.comap L.subtype (locallyIndicable_ker_injective L.subtype_injective)⟩
  have hu : UnionClosed P := by
    intro V _ S hd hc hv
    exact ⟨isTorsionFree_unionClosed V S hd hc fun L hl => (hv L hl).1,
      integralRanks_unionClosed V S hd hc fun L hl => (hv L hl).2.1,
      twistPreimages_unionClosed V S hd hc fun L hl => (hv L hl).2.2⟩
  have ht : TreeClosed P := by
    intro V _ T hv
    have hr := rankDenominator_of_selection T (d := 1) zero_lt_one
      (fun v => (hv v).2.1.denominator) (fun v => (hv v).2.2.1.selection)
    exact ⟨T.isTorsionFree (fun v => (hv v).1), fun m n A => by simpa using hr m n A,
      twistPreimages_treeClosed V T fun v => (hv v).2.2⟩
  refine h P hi ?_ hs hu ht (ClassT.extensionClosed hi hu ht)
  intro V _ hf hv hr
  exact ⟨hf, hr, hv.maximalPreimages, fun F _ f hk _ π =>
    (VirtuallyLocallyIndicable.of_kernel f hk hv).twists π⟩

theorem integralRanks_of_iterated_indicable_stabilizers
    (h : ∀ P : GroupClass.{u}, IsoClosed P →
      (∀ (H : Type u) [Group H], LocallyIndicable H → P H) →
      SubgroupClosed P → UnionClosed P → TreeClosed P → P G) :
    IsTorsionFree G ∧ IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      MaximalComplexRank G ∧ ∀ d : ℕ, ∀ π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ,
        Twists π ∧ BettiTwists π := by
  have hg : IsTorsionFree G ∧ IntegralRanks G ∧ TwistPreimages G := by
    apply iteratedTreeRanks
    intro P hi hv hs hu ht _
    refine h P hi ?_ hs hu ht
    intro V _ hl
    exact hv V (isTorsionFree_of_locallyIndicable hl)
      ⟨⊤, inferInstance, locallyIndicable_of_injective _ (⊤ : Subgroup V).subtype_injective hl⟩
      hl.integralRanks
  refine ⟨hg.1, hg.2.1, hg.2.1.centerValuedAtiyah, hg.2.2.1.maximal, ?_⟩
  intro d π
  exact ⟨hg.2.2.twists π, bettiTwists_of_twists π (hg.2.2.twists π)⟩

end B0194
