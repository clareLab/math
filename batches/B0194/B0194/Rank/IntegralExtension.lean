module

public import B0194.Rank.IndicableQuotientRank
public import B0194.Rank.RelativeImage

@[expose] public noncomputable section

namespace B0194

universe u

variable {F G H Q : Type u} [Group F] [Group G] [Group H] [Group Q]
  {p : G →* Q} {K : Subgroup G}

theorem IntegralRanks.of_injective (h : IntegralRanks G) {i : F →* G}
    (hi : Function.Injective i) : IntegralRanks F := by
  intro m n A
  rw [← vnRank_map_injective i hi A]
  exact h m n _

theorem IntegralRanks.comap_subtype (h : IntegralRanks K) (S : Subgroup G) :
    IntegralRanks (K.comap S.subtype) :=
  h.of_injective (comapInclusion_injective S.subtype_injective K)

structure IntegralExtension (p : G →* Q) (K : Subgroup G) : Prop
    extends RelativeExtension p K where
  integral : IntegralRanks K
  preimage : ∀ (L : Type u) [Group L] (r : L →* G), (∀ x, p (r x) = 1) →
    IntegralRanks (K.comap r) → IntegralRanks L

def IntegralTransfersOver (Q : Type u) [Group Q] : Prop :=
  ∀ (G : Type u) [Group G] (p : G →* Q) (K : Subgroup G), IntegralExtension p K →
    IntegralRanks G ∧ RankTransfer K

theorem IntegralExtension.ker (p : G →* Q) (hi : IntegralRanks p.ker) :
    IntegralExtension p p.ker := by
  refine ⟨RelativeExtension.ker p, hi, ?_⟩
  intro L _ r hr h
  let i := (MonoidHom.id L).codRestrict (p.ker.comap r) (fun x => hr x)
  exact h.of_injective (i := i) fun _ _ he => congrArg Subtype.val he

theorem IntegralExtension.restrict (h : IntegralExtension p K) (S : Subgroup Q) :
    IntegralExtension (comapInclusion p S) (K.comap (S.comap p).subtype) := by
  refine ⟨h.toRelativeExtension.restrict S, h.integral.comap_subtype _, ?_⟩
  intro L _ r hr
  exact h.preimage L ((S.comap p).subtype.comp r) fun x => congrArg Subtype.val (hr x)

theorem IntegralExtension.lift (h : IntegralExtension p K) (r : F →* G) {J : Subgroup F}
    (he : RelativeExtension (p.comp r) J) (hj : IntegralRanks J)
    (ht : ∀ (L : Type u) [Group L] (s : L →* F), (∀ x, r (s x) ∈ K) →
      IntegralRanks (J.comap s) → IntegralRanks L) : IntegralExtension (p.comp r) J := by
  refine ⟨he, hj, ?_⟩
  intro L _ s hs hi
  apply h.preimage L (r.comp s) hs
  let M := K.comap (r.comp s)
  exact ht M (s.comp M.subtype) (fun x => x.property) (hi.comap_subtype M)

theorem IntegralTransfersOver.comap (h : IntegralTransfersOver Q)
    {i : H →* Q} (hi : Function.Injective i) : IntegralTransfersOver H := by
  intro G _ p K hp
  have he (L : Type u) [Group L] (r : L →* G) (hr : ∀ x, i (p (r x)) = 1) :
      ∀ x, p (r x) = 1 := fun x => hi ((hr x).trans (map_one i).symm)
  exact h G (i.comp p) K
    ⟨⟨hp.normal, fun x hx => (congrArg i (show p x = 1 from hp.le hx)).trans (map_one i),
      fun L _ r hr => hp.transfer L r (he L r hr)⟩, hp.integral,
      fun L _ r hr => hp.preimage L r (he L r hr)⟩

theorem integralTransfersOver_subsingleton (H : Type u) [Group H] [Subsingleton H] :
    IntegralTransfersOver H := by
  intro G _ p K hp
  have he (x : G) : p x = 1 := Subsingleton.elim _ _
  exact ⟨hp.preimage G (MonoidHom.id G) he hp.integral, hp.transfer G (MonoidHom.id G) he⟩

theorem integralTransfersOver_unionClosed :
    UnionClosed.{u} (fun H _ => IntegralTransfersOver H) := by
  intro H _ S hs hc h G _ p K hp
  classical
  have hl (s : Finset G) : ∃ L : Subgroup G, (∀ g ∈ s, g ∈ L) ∧
      IntegralRanks L ∧ RankTransfer (K.comap L.subtype) := by
    obtain ⟨L, hL, he⟩ := finite_subset_of_directed_cover S hs hc (s.image p)
    exact ⟨L.comap p, fun g hg => he _ (Finset.mem_image_of_mem p hg),
      h L hL _ _ _ (hp.restrict L)⟩
  constructor
  · intro m n A
    obtain ⟨L, hr, B, rfl⟩ := exists_subgroup_matrix
      (fun L => IntegralRanks L ∧ RankTransfer (K.comap L.subtype)) hl A
    rw [vnRank_map_subtype]
    exact hr.1 m n B
  apply RankTransfer.of_local
  intro s
  obtain ⟨L, hs, _, ht⟩ := hl s
  exact ⟨L, hs, ht⟩

theorem integralTransfersOver_extensionClosed :
    ExtensionClosed.{u} (fun H _ => LocallyIndicable H) (fun H _ => IntegralTransfersOver H) := by
  intro H _ L _ h hl G _ p K hp
  let f := (QuotientGroup.mk' L).comp p
  have he : f.ker = L.comap p := by
    ext x
    exact QuotientGroup.eq_one_iff _
  obtain ⟨hi, ht⟩ := h _ _ _ (hp.restrict L)
  rw [← he] at hi ht
  exact ⟨hl.integralRanks_of_kernel f hi, (hl.rankTransfer f hi).trans ht⟩

end B0194
