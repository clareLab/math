module

public import B0194.Rank.RelativeApproximation
public import B0194.Rank.CenterSelection
public import B0194.Groups.TorsionFree

@[expose] public noncomputable section

namespace B0194

universe u

variable {G H Q : Type u} [Group G] [Group H] [Group Q]

theorem ClassT.transfersOver (h : ClassT Q) : TransfersOver Q := by
  refine h (fun V _ => TransfersOver V)
    (fun _ _ _ _ e he => he.comap (i := e.symm.toMonoidHom) e.symm.injective)
    ?_ transfersOver_unionClosed transfersOver_treeClosed
  intro V _ _ F _ p K hp
  have : Finite (F ⧸ p.ker) :=
    Finite.of_injective (QuotientGroup.kerLift p) (QuotientGroup.kerLift_injective p)
  have : p.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (RankTransfer.coamenable (isCoamenable_of_finiteIndex p.ker)).trans
    (hp.transfer _ p.ker.subtype fun x => x.property)

theorem ClassT.selection_comap {T : TreeAction Q} (h : ∀ v, ClassT (T.stab v))
    (p : G →* Q) (x y : T.V) :
    SelectionPreserved (((T.comap p).stab y).subgroupOf ((T.comap p).stab x)) := by
  intro F _ i hi he ι _ W t
  have hk : p.ker.comap ((T.comap p).stab x).subtype ≤ i.range := by
    rw [he]
    intro g hg
    change p g.val ∈ T.stab y
    rw [show p g.val = 1 from hg]
    exact Subgroup.one_mem _
  exact RelativeExtension.selection hi (h x).transfersOver
    ((RelativeExtension.ker p).restrict (T.stab x)) hk W t

def FinitePreimages (P : GroupClass.{u}) (Q : Type u) [Group Q] : Prop :=
  ∀ (G : Type u) [Group G] (p : G →* Q),
    (∀ L : Subgroup Q, Finite L → P (L.comap p)) → P G

variable {P : GroupClass.{u}}

theorem FinitePreimages.of_injective (h : FinitePreimages P Q) {i : H →* Q}
    (hi : Function.Injective i) : FinitePreimages P H := by
  intro F _ p hp
  apply h _ (i.comp p)
  intro L hL
  let j : L.comap i → L := comapInclusion i L
  have hj : Function.Injective j := comapInclusion_injective hi L
  exact hp (L.comap i) (Finite.of_injective j hj)

theorem FinitePreimages.restrict (hi : IsoClosed P) {p : G →* Q}
    (hp : ∀ L : Subgroup Q, Finite L → P (L.comap p))
    (S : Subgroup Q) (h : FinitePreimages P S) : P (S.comap p) := by
  apply h _ (comapInclusion p S)
  intro L hL
  let J := L.map S.subtype
  have hf : Finite J := ((Set.toFinite (L : Set S)).image S.subtype).to_subtype
  have hj : J.comap p ≤ S.comap p := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hx
    change p x ∈ S
    rw [← show y.val = p x from hy]
    exact y.property
  have he : L.comap (comapInclusion p S) = (J.comap p).subgroupOf (S.comap p) := by
    ext x
    constructor
    · exact fun hx => ⟨comapInclusion p S x, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      change comapInclusion p S x ∈ L
      rw [← show y = comapInclusion p S x from Subtype.ext he]
      exact hy
  rw [he]
  exact hi _ _ (Subgroup.subgroupOfEquivOfLe hj).symm (hp J hf)

theorem ClassT.finitePreimages (h : ClassT Q) (hi : IsoClosed P) (hu : UnionClosed P)
    (ht : ∀ (F : Type u) [Group F] (T : TreeAction F),
      (∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x))) →
      (∀ x, P (T.stab x)) → P F) : FinitePreimages P Q := by
  let R : GroupClass.{u} := fun V _ => ClassT V ∧ FinitePreimages P V
  suffices R Q from this.2
  refine h R ?_ ?_ ?_ ?_
  · intro V W _ _ e hv
    exact ⟨classT_isoClosed V W e hv.1,
      hv.2.of_injective (i := e.symm.toMonoidHom) e.symm.injective⟩
  · intro V _ hv
    refine ⟨fun _ _ hf _ _ => hf V hv, ?_⟩
    intro F _ p hp
    have he : (⊤ : Subgroup V).comap p = ⊤ := top_unique fun _ _ => trivial
    exact hi _ _ ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv) (hp ⊤ inferInstance)
  · intro V _ S hs hc hv
    refine ⟨classT_unionClosed V S hs hc fun L hl => (hv L hl).1, ?_⟩
    intro F _ p hp
    apply hu F ((fun L => L.comap p) '' S)
    · rw [directedOn_image]
      intro a ha b hb
      obtain ⟨c, h1, h2, h3⟩ := hs a ha b hb
      exact ⟨c, h1, Subgroup.comap_mono h2, Subgroup.comap_mono h3⟩
    · intro x
      obtain ⟨L, hl, hx⟩ := hc (p x)
      exact ⟨_, ⟨L, hl, rfl⟩, hx⟩
    · rintro _ ⟨L, hl, rfl⟩
      exact FinitePreimages.restrict hi hp L (hv L hl).2
  · intro V _ T hv
    refine ⟨classT_treeClosed V T fun v => (hv v).1, ?_⟩
    intro F _ p hp
    exact ht F (T.comap p) (fun x y _ => ClassT.selection_comap (T := T)
      (fun v => (hv v).1) p x y) fun v =>
        FinitePreimages.restrict hi hp (T.stab v) (hv v).2

end B0194
