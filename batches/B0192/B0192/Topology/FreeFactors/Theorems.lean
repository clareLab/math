module

public import B0192.Descent.FreeFactors.Theorems
public import B0192.Topology.CompactApproximation

public section

namespace B0192

open FundamentalInclusion Filter Monoid.Coprod

universe u

theorem compactFactorization : CompactFactorization.{u} := by
  intro X _ o
  constructor
  · intro h C ho _
    exact ⟨_, inferInstance, ambient ho, MonoidHom.id _, fun _ => rfl, h⟩
  intro h
  obtain ⟨P, I, t, p, l, C, ho, q, hp, hc, he, hk⟩ := exists_compact_approximation o
    (fun C _ => IsCompact C) (fun B hb ht => ⟨B, hb, le_rfl, ht, ht⟩)
  choose H g a b hr hh using fun i => h (C i) (ho i) (hc i)
  let f (i) := (a i).comp (q i)
  have he' (x) : ∀ᶠ i in l, b i (f i x) = p x :=
    (he x).mono fun i hi => (hr i (q i x)).trans hi
  have hk' (x) (hx : x ∈ p.ker) : ∀ᶠ i in l, f i x = 1 :=
    (hk x hx).mono fun i hi => by rw [show f i x = a i (q i x) from rfl, hi, map_one]
  have hi := locallyIndicable_of_eventually l p hp f b he' hk' (fun _ => ⊤)
    (fun i => isLocallyIndicable_of_injective _ (⊤ : Subgroup (H i)).subtype_injective (hh i).1)
    ⊤ (fun _ _ => Eventually.of_forall fun _ => Subgroup.mem_top _)
  let G := FundamentalGroup X o
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  refine ⟨isLocallyIndicable_of_injective e.toMonoidHom e.injective hi, fun K _ Y => ?_⟩
  obtain ⟨V, hv⟩ := CrossedProduct.exists_linnell_of_eventually p hp l f b he' hk' Y (by
    intro i Z
    obtain ⟨W, hw⟩ := (hh i).2 K Z
    exact ⟨W, Z.isLinnell_of_isHughesFree hw⟩)
  exact ⟨V, Y.isHughesFree_of_isLinnell hi hv⟩

theorem freeProduct_bot_equiv (G : Type u) [Group G] :
    Nonempty (Monoid.Coprod G (⊥ : Subgroup G) ≃* G) := by
  let f := lift (MonoidHom.id G) (1 : (⊥ : Subgroup G) →* G)
  have h : (inl : G →* Monoid.Coprod G (⊥ : Subgroup G)).comp f = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · rfl
    apply MonoidHom.ext
    intro x
    rw [Subsingleton.elim x 1, map_one, map_one]
  exact ⟨MulEquiv.ofBijective f ⟨(show Function.LeftInverse inl f from
    fun x => DFunLike.congr_fun h x).injective, fun x => ⟨inl x, rfl⟩⟩⟩

theorem coverFreeFactorDescent : CoverFreeFactorDescent.{u} := by
  intro X _ _ _ _ o K _ hm ht h
  refine (freeFactorDescent K _ ht ?_).2
  intro H _ hf hn i hi
  obtain ⟨E, t, p, e, hp, he, _, _, hE, _, ⟨d⟩⟩ := hm.exists_cover o i.range
  let _ := t
  let _ := hE
  let a := d.trans (MonoidHom.ofInjective hi).symm
  have hfg : IsMulFG (FundamentalGroup E e) :=
    IsMulFG.of_surjective a.symm.toMonoidHom a.symm.surjective
  rcases h E p e hp he a.symm.injective.nontrivial hfg with hu | hu
  · have hh := isHughesFreeEmbeddable_of_mulEquiv a ((compactFactorization E e).mpr hu)
    have hv := virtualIndicability_and_linnell_of_hughesFree K hh
    exact ⟨H, (⊥ : Subgroup H), inferInstance, inferInstance, hn, freeProduct_bot_equiv H, hv⟩
  obtain ⟨A, B, _, _, ha, ⟨b⟩, hN, hl⟩ := hu
  exact ⟨A, B, inferInstance, inferInstance, ha, ⟨b.trans a⟩, hN, hl⟩


end B0192
