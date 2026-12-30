module

public import B0192.Topology.CompactCharacters
public import B0192.Topology.InfiniteCover
public import B0192.GraphRing.VirtualCharacter

@[expose] public section

namespace B0192

open FundamentalInclusion

universe u

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G]

def NoncompactCoverCharacters (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → X),
    IsCoveringMap p → ¬ CompactSpace E → ∀ e : E, Nontrivial (FundamentalGroup E e) →
      ∀ (A : Set E) (ha : e ∈ A), IsCompact A → IsPathConnected A →
        Function.Surjective (ambient ha) → ∀ (B : Set E) (h : A ⊆ B), IsCompact B →
          ∃ χ : FundamentalGroup B ⟨e, h ha⟩ →* Multiplicative ℤ,
            Function.Surjective (χ.comp (inclusion ha h))

theorem exists_character_of_locallyIndicable [Nontrivial G] [IsMulFG G]
    (hg : IsLocallyIndicable G) :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨χ, hχ⟩ := hg ⊤ top_ne_bot (Subgroup.isMulFG_top_iff.mpr inferInstance)
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  exact ⟨χ.comp e.toMonoidHom, hχ.comp e.surjective⟩

theorem IsThreeManifold.fg_of_compact_surjective [T2Space X] [ConnectedSpace X]
    (hm : IsThreeManifold X) {o : X} {A : Set X} (ha : o ∈ A) (hc : IsCompact A)
    (hs : Function.Surjective (ambient ha)) : IsMulFG (FundamentalGroup X o) := by
  obtain ⟨V, _, hv, _, H, hf, he⟩ := hm.exists_fg_of_compact o A hc
  have hh : H = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨a, rfl⟩ := hs g
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
    change ambient ha (FundamentalGroup.fromPath a.asHom) ∈ H
    rw [← hp]
    exact he (p.map continuous_subtype_val) (fun t => hv (p t).2)
  rw [hh] at hf
  exact Subgroup.isMulFG_top_iff.mp hf

theorem noncompactCoverCharacters_of_locallyIndicable [T2Space X] [PathConnectedSpace X]
    (hm : IsThreeManifold X) (x : X) (hl : IsLocallyIndicable (FundamentalGroup X x)) :
    NoncompactCoverCharacters X := by
  intro E _ _ p hp _ e hn A ha hc ht hs
  let _ := t2Space_of_covering hp
  have hE := hm.of_localHomeomorph hp.isLocalHomeomorph
  let _ := hE.fg_of_compact_surjective ha hc hs
  let _ := hp.fundamentalGroupMulAction (p e)
  obtain ⟨d⟩ := covering_group_equiv hp e
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (p e) x
  let H := MulAction.stabilizer (FundamentalGroup X (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e})
  let f := a.toMonoidHom.comp (H.subtype.comp d.toMonoidHom)
  have hi : Function.Injective f := a.injective.comp (H.subtype_injective.comp d.injective)
  exact (surjective_character_iff hE ha hc ht hs).mp
    (exists_character_of_locallyIndicable (isLocallyIndicable_of_injective f hi hl))

theorem NoncompactCoverCharacters.infiniteIndex [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (hc : NoncompactCoverCharacters X) (hm : IsThreeManifold X) (x : X)
    (L : Subgroup (FundamentalGroup X x)) (hn : L ≠ ⊥) (hf : L.FG) (hi : L.index = 0) :
    ∃ χ : L →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨E, t, p, e, hp, _, h₂, _, ht, hnc, he, ⟨d⟩⟩ := hm.exists_noncompact_cover x L hi
  let _ := t
  let _ := h₂
  let _ := ht
  let _ := (Subgroup.nontrivial_iff_ne_bot L).mpr hn
  let _ := d.symm.injective.nontrivial
  let _ : IsMulFG L := hf
  let _ : IsMulFG (FundamentalGroup E e) :=
    IsMulFG.of_surjective d.symm.toMonoidHom d.symm.surjective
  obtain ⟨A, ha, hA, ht', hs⟩ := exists_compact_surjective e
  obtain ⟨χ, hχ⟩ := (surjective_character_iff he ha hA ht' hs).mpr
    (hc E p hp hnc e inferInstance A ha hA ht' hs)
  exact ⟨χ.comp d.symm.toMonoidHom, hχ.comp d.symm.surjective⟩

theorem exists_character_of_finiteIndex (χ : G →* Multiplicative ℤ)
    (hs : Function.Surjective χ) (L : Subgroup G) (hi : L.index ≠ 0) :
    ∃ φ : L →* Multiplicative ℤ, Function.Surjective φ := by
  obtain ⟨a, ha⟩ := hs (Multiplicative.ofAdd 1)
  obtain ⟨n, hn, _, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi a
  have he : χ (a ^ n) ≠ 1 := by
    rw [map_pow, ha, ← ofAdd_nsmul, ne_eq, ofAdd_eq_one, nsmul_eq_mul, mul_one]
    exact_mod_cast hn.ne'
  obtain ⟨φ, hφ, _⟩ := exists_surjective_same_kernel (χ.comp L.subtype) ⟨_, h⟩ he
  exact ⟨φ, hφ⟩

theorem NoncompactCoverCharacters.locallyIndicable [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (hc : NoncompactCoverCharacters X) (hm : IsThreeManifold X) (x : X)
    (N : Subgroup (FundamentalGroup X x)) (χ : N →* Multiplicative ℤ)
    (hs : Function.Surjective χ) : IsLocallyIndicable N := by
  intro H hn hf
  by_cases hi : H.index = 0
  · have hi' : (H.map N.subtype).index = 0 := by
      rw [Subgroup.index_map_subtype, hi, zero_mul]
    have hn' := mt (Subgroup.map_eq_bot_iff_of_injective H N.subtype_injective).mp hn
    let _ : IsMulFG H := hf
    let d := H.equivMapOfInjective N.subtype N.subtype_injective
    obtain ⟨φ, hφ⟩ := hc.infiniteIndex hm x _ hn'
      (IsMulFG.of_surjective d.toMonoidHom d.surjective) hi'
    exact ⟨φ.comp d.toMonoidHom, hφ.comp d.surjective⟩
  exact exists_character_of_finiteIndex χ hs H hi

end B0192
