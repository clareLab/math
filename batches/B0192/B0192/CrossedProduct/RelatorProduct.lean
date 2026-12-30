module

public import B0192.CrossedProduct.AlternatingPrefix
public import B0192.GraphRing.RelatorSupport
public import B0192.Tree.RelatorEquiv

public section

namespace B0192

universe u

open Monoid.Coprod

variable {ι : Type u}

theorem letterProduct_quotient (t : ι) (L : List (letterPairs t))
    (h : HasRelativeEmbedding (coprodWord L))
    (hg : IsLocallyIndicable (Monoid.Coprod (letterSubgroup {t}) (complementarySubgroup t) ⧸
      Subgroup.normalClosure {coprodWord L})) :
    HasCohenLyndonBasis (letterProduct t L) ∧ IsHereditarilyHughesFreeEmbeddable
      (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}) := by
  obtain ⟨e, _, _, he⟩ := (isAmalgam_letterSubgroup {t}).exists_coprod_equiv
  have hh := isHereditarilyHughesFreeEmbeddable_of_injective (letterSubgroup {t}).subtype
    Subtype.coe_injective (isHereditarilyHughesFreeEmbeddable_freeGroup ι)
  have hc := RelativeCombination.hereditarily_embeddable h.2.1 h.1.1 h.1.2 hg hh
    (isHereditarilyHughesFreeEmbeddable_complementarySubgroup t)
  obtain ⟨d, _⟩ := exists_equiv_relator e (coprodWord L)
  have he' : e (coprodWord L) = letterProduct t L := he L
  rw [← he']
  exact ⟨h.2.2.map_equiv e, isHereditarilyHughesFreeEmbeddable_of_mulEquiv d hc⟩

theorem oneRelatorCoherence_of_product
    (h : ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasRelativeEmbedding w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}))
    (hs : ∀ (ι : Type u) [Finite ι] (t : ι) (L : List (letterPairs t)), 2 ≤ L.length →
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) →
      ¬ IsProperPower (letterProduct t L) →
      Set.InjOn (QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L}) ∘
        letterPrefix t L) ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool))) :
    OneRelatorCoherence.{u} := by
  apply oneRelatorCoherence_iff_alternating.mpr
  intro ι k _ _ t L hn hx hm hp n hpos
  have hw : ¬ IsProperPower (letterProduct t L) := by
    rintro ⟨y, m, hy, he⟩
    exact hp y m hy he
  obtain ⟨e, _, _, he⟩ := (isAmalgam_letterSubgroup {t}).exists_coprod_equiv
  have he' (M) : e (coprodWord M) = letterProduct t M := he M
  have hmin (M) (hc : IsConj (coprodWord L) (coprodWord M)) : L.length ≤ M.length := by
    apply hm M
    rw [← he', ← he']
    exact e.toMonoidHom.map_isConj hc
  have hmix : IsMixed (coprodWord L) :=
    alternatingProduct_mixed (l := inl) (r := inr)
      (P := Monoid.Coprod (letterSubgroup {t}) (complementarySubgroup t)) hn hmin
  have hp' : ¬ IsProperPower (coprodWord L) := by
    intro ht
    apply hw
    rw [← he']
    exact ht.map e.toMonoidHom
  have ha := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup {t})).1
  have hb := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (complementarySubgroup t)).1
  obtain ⟨hc, hg⟩ := h _ _ _ ha hb hmix hp'
  obtain ⟨hbasis, hh⟩ := letterProduct_quotient t L hc hg
  exact isCoherent_letterProduct_power t L k (by omega)
    (letterProduct_ne_one t L (by omega) hm) hbasis hh (hs ι t L hn hx hm hw) n hpos

end B0192
