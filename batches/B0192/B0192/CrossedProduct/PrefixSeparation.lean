module

public import B0192.CrossedProduct.LetterPrefixes

public section

namespace B0192

universe u

open Monoid.Coprod

theorem oneRelatorCoherence_of_three_or_more_pairs
    (h : ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasRelativeEmbedding w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}))
    (hs : ∀ (ι : Type u) [Finite ι] (t : ι) (L : List (letterPairs t)), 3 ≤ L.length →
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) →
      ¬ IsProperPower (letterProduct t L) →
      Set.InjOn (QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L}) ∘
        letterPrefix t L) ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool))) :
    OneRelatorCoherence.{u} := by
  apply oneRelatorCoherence_of_product h
  intro ι _ t L hn hx hm hp
  by_cases ht : 3 ≤ L.length
  · exact hs ι t L ht hx hm hp
  apply injOn_letterPrefix_of_two_pairs t L (by omega) hx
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
    intro hy
    apply hp
    rw [← he']
    exact hy.map e.toMonoidHom
  have ha := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup {t})).1
  have hb := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (complementarySubgroup t)).1
  exact (h _ _ _ ha hb hmix hp').1.1

end B0192
