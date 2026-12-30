module

public import B0194.Rank.RankTransfer
public import B0194.Rank.SemidirectFolner

@[expose] public noncomputable section

namespace B0194

open scoped Classical

universe u

variable {F G H Q : Type u} [Group F] [Group G] [Group H] [Group Q]
  {p : G →* Q} {K : Subgroup G}

structure RelativeExtension (p : G →* Q) (K : Subgroup G) : Prop where
  normal : K.Normal
  le : K ≤ p.ker
  transfer : ∀ (L : Type u) [Group L] (r : L →* G), (∀ x, p (r x) = 1) →
    RankTransfer (K.comap r)

def TransfersOver (Q : Type u) [Group Q] : Prop :=
  ∀ (G : Type u) [Group G] (p : G →* Q) (K : Subgroup G), RelativeExtension p K →
    RankTransfer K

theorem RelativeExtension.ker (p : G →* Q) : RelativeExtension p p.ker := by
  refine ⟨inferInstance, le_rfl, ?_⟩
  intro L _ r hr
  rw [show p.ker.comap r = ⊤ from top_unique fun g _ => hr g]
  exact RankTransfer.top

theorem TransfersOver.comap (h : TransfersOver Q) {i : H →* Q} (hi : Function.Injective i) :
    TransfersOver H := by
  intro G _ p K hp
  apply h G (i.comp p)
  refine ⟨hp.normal, fun x hx => ?_, fun L _ r hr => hp.transfer L r fun y => ?_⟩
  · exact (congrArg i (show p x = 1 from hp.le hx)).trans (map_one i)
  · exact hi ((hr y).trans (map_one i).symm)

theorem RelativeExtension.restrict (h : RelativeExtension p K) (S : Subgroup Q) :
    RelativeExtension (comapInclusion p S) (K.comap (S.comap p).subtype) := by
  have := h.normal
  refine ⟨inferInstance, fun x hx => Subtype.ext (h.le hx), ?_⟩
  intro L _ r hr
  exact h.transfer L ((S.comap p).subtype.comp r) fun y => congrArg Subtype.val (hr y)

theorem RelativeExtension.lift (h : RelativeExtension p K) (r : F →* G)
    {J : Subgroup F} (hn : J.Normal) (hl : J ≤ K.comap r)
    (ht : ∀ (L : Type u) [Group L] (s : L →* F), (∀ x, r (s x) ∈ K) →
      RankTransfer (J.comap s)) : RelativeExtension (p.comp r) J := by
  refine ⟨hn, fun _ hx => h.le (hl hx), ?_⟩
  intro L _ s hs
  have ha := h.transfer L (r.comp s) hs
  exact ha.trans (ht _ (s.comp (K.comap (r.comp s)).subtype) fun x => x.property)

theorem transfersOver_subsingleton (H : Type u) [Group H] [Subsingleton H] :
    TransfersOver H := by
  intro G _ p K hp
  exact hp.transfer G (MonoidHom.id G) fun _ => Subsingleton.elim _ _

theorem transfersOver_unionClosed : UnionClosed.{u} (fun H _ => TransfersOver H) := by
  intro H _ S hs hc h G _ p K hp
  apply RankTransfer.of_local
  intro t
  obtain ⟨L, hl, he⟩ := finite_subset_of_directed_cover S hs hc (t.image p)
  exact ⟨L.comap p, fun g hg => he _ (Finset.mem_image_of_mem p hg),
    h L hl _ _ _ (hp.restrict L)⟩

theorem transfersOver_extensionClosed :
    ExtensionClosed.{u} (fun H _ => IsAmenable H) (fun H _ => TransfersOver H) := by
  intro H _ L _ h ha G _ p K hp
  let f := (QuotientGroup.mk' L).comp p
  have hc := isCoamenable_ker_of_isAmenable f (ha.subgroup f.range)
  rw [show f.ker = L.comap p by ext x; exact QuotientGroup.eq_one_iff _] at hc
  exact (RankTransfer.coamenable hc).trans (h _ _ _ (hp.restrict L))

theorem isAmenable_commGroup (A : Type u) [CommGroup A] : IsAmenable A := by
  intro S η hη
  obtain ⟨P, U, hp, hu, hb, hs⟩ := abelian_folner S (half_pos hη)
  refine ⟨P, hp, fun s h => ?_⟩
  have he : P.image (s * ·) ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hs s h y hy
  have hl := card_symmDiff_le_of_subset hu he
    (Finset.card_image_of_injective P (mul_right_injective s)).symm
  linarith

end B0194
