module

public import B0194.Rank.IntegralQuotientTree
public import B0194.Rank.SubfieldRelativeTree
public import B0194.Groups.TorsionFree

@[expose] public noncomputable section

namespace B0194

universe u

variable {G H Q : Type u} [Group G] [Group H] [Group Q] {K : Subgroup G}
  {p : G →* Q} {k : Subfield ℂ}

structure IntegralRelativeMaximality (k : Subfield ℂ) (Q : Type u) [Group Q] : Prop where
  integral : IntegralTransfersOver Q
  maximal : ∀ (G : Type u) [Group G] (p : G →* Q) (K : Subgroup G),
    IntegralExtension p K → RelativeExtensionOver k p K → RelativelyMaximal k G K

namespace IntegralRelativeMaximality

theorem comap (h : IntegralRelativeMaximality k Q) {i : H →* Q} (hi : Function.Injective i) :
    IntegralRelativeMaximality k H := by
  refine ⟨h.integral.comap hi, ?_⟩
  intro G _ p K hp hr
  have he (L : Type u) [Group L] (r : L →* G) (ha : ∀ x, i (p (r x)) = 1) :
      ∀ x, p (r x) = 1 := fun x => hi ((ha x).trans (map_one i).symm)
  have hk : K ≤ (i.comp p).ker := fun x hx =>
    (congrArg i (show p x = 1 from hp.le hx)).trans (map_one i)
  exact h.maximal G (i.comp p) K
    ⟨⟨hp.normal, hk, fun L _ r ha => hp.transfer L r (he L r ha)⟩, hp.integral,
      fun L _ r ha => hp.preimage L r (he L r ha)⟩
    ⟨hr.normal, hk, fun L _ r ha => hr.maximal L r (he L r ha)⟩

theorem of_subsingleton (k : Subfield ℂ) (H : Type u) [Group H] [Subsingleton H] :
    IntegralRelativeMaximality k H :=
  ⟨integralTransfersOver_subsingleton H, fun G _ p K _ =>
    relativeMaximalityOver_subsingleton k H G p K⟩

theorem unionClosed (k : Subfield ℂ) :
    UnionClosed.{u} (fun H _ => IntegralRelativeMaximality k H) := by
  intro H _ S hs hc h
  refine ⟨integralTransfersOver_unionClosed H S hs hc (fun L hl => (h L hl).integral), ?_⟩
  intro G _ p K hp hr
  classical
  apply relativelyMaximal_of_local
  intro t
  obtain ⟨L, hl, he⟩ := finite_subset_of_directed_cover S hs hc (t.image p)
  exact ⟨L.comap p, fun g hg => he _ (Finset.mem_image_of_mem p hg),
    (h L hl).maximal _ _ _ (hp.restrict L) (hr.restrict L)⟩

theorem extensionClosed (k : Subfield ℂ) :
    ExtensionClosed.{u} (fun H _ => LocallyIndicable H)
      (fun H _ => IntegralRelativeMaximality k H) := by
  intro H _ L _ h hl
  refine ⟨integralTransfersOver_extensionClosed H L h.integral hl, ?_⟩
  intro G _ p K hp hr
  let f := (QuotientGroup.mk' L).comp p
  have he : f.ker = L.comap p := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hi : IntegralRanks f.ker := by
    rw [he]
    exact (h.integral _ _ _ (hp.restrict L)).1
  have hm := hl.relativelyMaximal f hi k
  rw [he] at hm
  exact hm.trans (h.maximal _ _ _ (hp.restrict L) (hr.restrict L))

open WreathProduct in
theorem selection (h : IntegralRelativeMaximality k Q) (hp : IntegralExtension p K)
    (hr : RelativeExtensionOver k p K) (J : Subgroup G) (hj : K ≤ J) :
    SelectionPreservedOver k J := by
  have := hp.normal
  intro F _ i hi he ι _ W t
  have hk : K ≤ i.range := by rwa [he]
  have hd := GroupDouble.integralExtension (kernel_le K i hk)
    (WreathProduct.integralExtension hp)
  have ha := GroupDouble.relativeExtensionOver (kernel_le K i hk)
    (WreathProduct.relativeExtensionOver hr)
  exact PPSubspaceOver.selection_induced_of_wreath hi hk (h.maximal _ _ _ hd ha) W t

theorem treeClosed (k : Subfield ℂ) :
    TreeClosed.{u} (fun H _ => IntegralRelativeMaximality k H) := by
  intro H _ T h
  refine ⟨integralTransfersOver_treeClosed H T (fun v => (h v).integral), ?_⟩
  intro G _ p K hp hr
  let U := T.comap p
  have hk (v : U.V) : K ≤ U.stab v := by
    intro g hg
    change p g ∈ T.stab v
    rw [show p g = 1 from hp.le hg]
    exact Subgroup.one_mem _
  have hv (v : U.V) : RelativelyMaximal k (U.stab v) (K.comap (U.stab v).subtype) :=
    (h v).maximal _ _ _ (hp.restrict (T.stab v)) (hr.restrict (T.stab v))
  have hs : ∀ x y, U.graph.Adj x y →
      SelectionPreservedOver k ((U.stab y).subgroupOf (U.stab x)) := by
    intro x y _
    exact (h x).selection (hp.restrict (T.stab x)) (hr.restrict (T.stab x)) _
      fun _ hx => hk y hx
  intro s hd he m n A
  exact le_antisymm (TreeAction.rank_le_of_agreesOver (T := U) hs s
    (fun v => (hv v).agreesOver hd he) A) (hd _ _ A)

end IntegralRelativeMaximality

open IntegralRelativeMaximality in
theorem ClassQ.integralRelativeMaximality (h : ClassQ Q) (k : Subfield ℂ) :
    IntegralRelativeMaximality k Q :=
  h (fun H _ => IntegralRelativeMaximality k H)
    (fun _ _ _ _ e he => he.comap (i := e.symm.toMonoidHom) e.symm.injective)
    (fun H _ _ => of_subsingleton k H)
    (fun _ _ L he => he.comap L.subtype_injective)
    (unionClosed k) (treeClosed k) (extensionClosed k)

theorem ClassQ.relativelyMaximal (h : ClassQ Q) (p : G →* Q) (hi : IntegralRanks p.ker)
    (k : Subfield ℂ) : RelativelyMaximal k G p.ker :=
  (h.integralRelativeMaximality k).maximal G p p.ker
    (IntegralExtension.ker p hi) (RelativeExtensionOver.ker p k)

theorem quotientAtiyah : Statements.QuotientAtiyah.{u} := by
  intro G _ K _ ht hi h
  refine ⟨isTorsionFree_of_classQ_quotient K ht h, (h.quotientAtiyah hi).1, ?_⟩
  intro k
  have hk : IntegralRanks (QuotientGroup.mk' K).ker := by rwa [QuotientGroup.ker_mk']
  have hm := h.relativelyMaximal (QuotientGroup.mk' K) hk k
  rwa [QuotientGroup.ker_mk'] at hm

end B0194
