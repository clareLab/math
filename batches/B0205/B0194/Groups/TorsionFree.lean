module

public import B0194.Groups.QuotientClass
public import B0194.Groups.TreeFixedPoint

@[expose] public noncomputable section

namespace B0194

universe u

section TorsionFree

variable {G H : Type*} [Group G] [Group H]

theorem isOfFinOrder_map (f : G →* H) {g : G} (hg : IsOfFinOrder g) : IsOfFinOrder (f g) := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hgn, map_one]⟩

theorem isOfFinOrder_subtype {K : Subgroup G} {x : K} (hx : IsOfFinOrder (x : G)) :
    IsOfFinOrder x := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (by simpa using hxn)⟩

theorem isTorsionFree_of_injective (f : G →* H) (hf : Function.Injective f)
    (hH : IsTorsionFree H) : IsTorsionFree G := fun g hg =>
  hf ((hH (f g) (isOfFinOrder_map f hg)).trans f.map_one.symm)

theorem isTorsionFree_subgroup (K : Subgroup G) (hG : IsTorsionFree G) : IsTorsionFree K :=
  isTorsionFree_of_injective K.subtype K.subtype_injective hG

theorem isTorsionFree_of_locallyIndicable (hG : LocallyIndicable G) : IsTorsionFree G := by
  intro g hg
  by_contra hne
  have hbot : Subgroup.zpowers g ≠ ⊥ := by rwa [Ne, Subgroup.zpowers_eq_bot]
  have hfg : (Subgroup.zpowers g).FG :=
    (Subgroup.fg_iff _).2 ⟨{g}, (Subgroup.zpowers_eq_closure g).symm, Set.finite_singleton g⟩
  obtain ⟨f, hf⟩ := hG _ hbot hfg
  have hfin : (Subgroup.zpowers g : Set G).Finite := by
    rw [← hg.powers_eq_zpowers]
    exact hg.finite_powers
  have : Finite (Subgroup.zpowers g) := hfin.to_subtype
  have : Finite ℤ := Finite.of_surjective (fun x => Multiplicative.toAdd (f x))
    (Multiplicative.toAdd.surjective.comp hf)
  exact not_finite ℤ

theorem isTorsionFree_of_extension (K : Subgroup G) [K.Normal] (hK : IsTorsionFree K)
    (hQ : IsTorsionFree (G ⧸ K)) : IsTorsionFree G := by
  intro g hg
  have h1 : (QuotientGroup.mk' K g) = 1 := hQ _ (isOfFinOrder_map _ hg)
  have hgK : g ∈ K := (QuotientGroup.eq_one_iff g).1 h1
  have h2 := hK ⟨g, hgK⟩ (isOfFinOrder_subtype hg)
  exact congrArg Subtype.val h2

end TorsionFree

theorem TreeAction.isTorsionFree {G : Type u} [Group G] (T : TreeAction G)
    (hT : ∀ x : T.V, IsTorsionFree (T.stab x)) : IsTorsionFree G := by
  intro g hg
  obtain ⟨x, hx⟩ := T.exists_fixed_of_isOfFinOrder hg
  exact congrArg Subtype.val (hT x ⟨g, hx⟩ (isOfFinOrder_subtype hg))

theorem isTorsionFree_isoClosed : IsoClosed.{u} (fun G _ => IsTorsionFree G) := by
  intro G H _ _ e hG
  exact isTorsionFree_of_injective e.symm.toMonoidHom e.symm.injective hG

theorem isTorsionFree_subgroupClosed : SubgroupClosed.{u} (fun G _ => IsTorsionFree G) :=
  fun _ _ K hG => isTorsionFree_subgroup K hG

theorem isTorsionFree_unionClosed : UnionClosed.{u} (fun G _ => IsTorsionFree G) := by
  intro G _ S _ hcov hS g hg
  obtain ⟨K, hK, hgK⟩ := hcov g
  exact congrArg Subtype.val (hS K hK ⟨g, hgK⟩ (isOfFinOrder_subtype hg))

theorem isTorsionFree_treeClosed : TreeClosed.{u} (fun G _ => IsTorsionFree G) :=
  fun _ _ T hT => T.isTorsionFree hT

theorem isTorsionFree_extensionClosed :
    ExtensionClosed.{u} (fun H _ => LocallyIndicable H) (fun G _ => IsTorsionFree G) :=
  fun _ _ K _ hK hQ => isTorsionFree_of_extension K hK (isTorsionFree_of_locallyIndicable hQ)

theorem ClassQ.isTorsionFree {G : Type u} [Group G] (hG : ClassQ G) : IsTorsionFree G :=
  hG (fun G _ => IsTorsionFree G) isTorsionFree_isoClosed
    (fun _ _ h g _ => @Subsingleton.elim _ h g 1) isTorsionFree_subgroupClosed
    isTorsionFree_unionClosed isTorsionFree_treeClosed isTorsionFree_extensionClosed

theorem ClassC.isTorsionFree {G : Type u} [Group G] (hG : ClassC G) : IsTorsionFree G :=
  hG (fun G _ => IsTorsionFree G) isTorsionFree_isoClosed (fun _ _ h _ _ => h)
    isTorsionFree_subgroupClosed isTorsionFree_unionClosed isTorsionFree_treeClosed
    isTorsionFree_extensionClosed

theorem isTorsionFree_of_indicableStabilizers {G : Type u} [Group G] (T : TreeAction G)
    (hT : ∀ x : T.V, LocallyIndicable (T.stab x)) : IsTorsionFree G :=
  T.isTorsionFree fun x => isTorsionFree_of_locallyIndicable (hT x)

theorem isTorsionFree_of_separableEdges {G L : Type u} [Group G] [Group L] (T : TreeAction G)
    (f : G →* L) (hL : IsTorsionFree L)
    (hf : ∀ x : T.V, Function.Injective (f.comp (T.stab x).subtype)) : IsTorsionFree G :=
  T.isTorsionFree fun x =>
    isTorsionFree_of_injective (f.comp (T.stab x).subtype) (hf x) hL

theorem isTorsionFree_of_classQ_quotient {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    (hK : IsTorsionFree K) (hQ : ClassQ (G ⧸ K)) : IsTorsionFree G :=
  isTorsionFree_of_extension K hK hQ.isTorsionFree

end B0194
