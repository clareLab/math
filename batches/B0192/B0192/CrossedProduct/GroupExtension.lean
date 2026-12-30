module

public import B0192.CrossedProduct.QuotientIndependence
public import B0192.LocallyIndicable.Kernel

public section

namespace B0192

universe u

variable {G K : Type u} [Group G] [DivisionRing K] {N : Subgroup G} [N.Normal]

theorem isLocallyIndicable_of_quotient (hn : IsLocallyIndicable N)
    (hq : IsLocallyIndicable (G ⧸ N)) : IsLocallyIndicable G :=
  isLocallyIndicable_of_ker (QuotientGroup.mk' N) (by rwa [QuotientGroup.ker_mk']) hq

namespace CrossedProduct

variable (X : CrossedProduct K G) {B : DivRep (X.sub N)}
  {s : G ⧸ N → G} {Y : CrossedProduct B.D (G ⧸ N)}

theorem isHughesFree_quotientRep (hb : X.IsHughesFree N B) (hs : ∀ a, (s a : G ⧸ N) = a)
    (q : X.R →+* Y.R) (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) {E : DivRep (Y.sub ⊤)}
    (he : Y.IsHughesFree ⊤ E) : X.IsHughesFree ⊤ (X.quotientRep q E) := by
  let L : Subgroup G := ⊤
  let π := (QuotientGroup.mk' N).comp L.subtype
  let e : (G ⧸ N) ≃* (⊤ : Subgroup (G ⧸ N)) := Subgroup.topEquiv.symm
  have hy := isLocallyIndicable_of_injective e.toMonoidHom e.injective he.1
  have hl := isLocallyIndicable_of_injective L.subtype L.subtype_injective
    (isLocallyIndicable_of_quotient hb.1 hy)
  apply X.isHughesFree_of_isLinnell hl
  apply X.isLinnell_of_powerIndependentCharacters (X.isEpic_quotientRep q hq hu E hb.2.2.1 he.2.2.1)
  intro H hf hn
  by_cases hh : H.map π = ⊥
  · have hm : H ≤ N.subgroupOf L := by
      intro x hx
      have ht : π x ∈ H.map π := ⟨x, hx, rfl⟩
      rw [hh, Subgroup.mem_bot] at ht
      exact (QuotientGroup.eq_one_iff (x : G)).mp ht
    obtain ⟨χ, hχ⟩ := hl H hn hf
    refine ⟨χ, hχ, fun P hp β _ _ _ => ?_⟩
    refine X.isPowerIndependent_of_linnell_restriction le_top
      (X.isLinnell_of_isHughesFree hb) ((Y.totalMap E).comp Y.coeff) ?_ (hp.trans hm) β
    intro x y h
    change Y.totalMap E (Y.coeff (B.map x)) = Y.totalMap E (q y.val)
    rw [← hq, h]
  let _ : IsMulFG H := hf
  have hfg : (H.map π).FG := IsMulFG.of_surjective _ (π.subgroupMap_surjective H)
  obtain ⟨χ, hχ⟩ := hy _ hh hfg
  refine ⟨χ.comp (π.subgroupMap H), hχ.comp (π.subgroupMap_surjective H), ?_⟩
  apply X.isPowerIndependentAlong_of_independentCosets
    (X.independentCosets_quotientRep hs q hq hu E (Y.isLinnell_of_isHughesFree he)
      (kernelSubgroup χ))
  intro x
  change π x ∈ kernelSubgroup χ ↔ χ (π.subgroupMap H x) = 1
  rw [mem_kernelSubgroup]
  exact ⟨fun h => h.choose_spec, fun h => ⟨(π.subgroupMap H x).2, h⟩⟩

end CrossedProduct

theorem extensionCombination : ExtensionCombination.{u} := by
  intro G K _ _ N _ X B hb s hs
  constructor
  · obtain ⟨Y, q, hq, hu⟩ := X.exists_quotient_representation hs hb
    exact ⟨Y, q, X.injective_quotient_representation hs hb.2.1 hq hu, hq, hu⟩
  · rintro Y q hq hu ⟨E, he⟩
    exact ⟨_, X.isHughesFree_quotientRep hb hs q hq hu he⟩

theorem hasHughesFree_of_quotient (X : CrossedProduct K G) (hn : X.HasHughesFree N)
    (hy : IsHughesFreeEmbeddable (G ⧸ N)) : X.HasHughesFree ⊤ := by
  obtain ⟨B, hb⟩ := hn
  choose s hs using fun a : G ⧸ N => QuotientGroup.mk_surjective a
  obtain ⟨h, ht⟩ := extensionCombination G K N X B hb s hs
  obtain ⟨Y, q, -, hq, hu⟩ := h
  exact ht Y q hq hu (hy.2 _ Y)

end B0192
