module

public import B0192.Tree.PrefixIndex
public import B0192.GraphRing.DistinctPrefixes
public import B0192.CrossedProduct.RelatorProduct

public section

namespace B0192

open Monoid.Coprod

universe u

theorem oneRelatorCoherence_of_relativeEmbedding
    (h : ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasRelativeEmbedding w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) :
    OneRelatorCoherence.{u} := by
  apply oneRelatorCoherence_of_product h
  intro ι _ t L hn hx hm hp
  let A := letterSubgroup ({t} : Set ι)
  let B := complementarySubgroup t
  let w := coprodWord L
  let p := relatorProjection w
  let q := QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L})
  obtain ⟨e, he, hf, he'⟩ := (isAmalgam_letterSubgroup {t}).exists_coprod_equiv
  have heq (M) : e (coprodWord M) = letterProduct t M := he' M
  have hmin (M) (hc : IsConj (coprodWord L) (coprodWord M)) : L.length ≤ M.length := by
    apply hm M
    rw [← heq, ← heq]
    exact e.toMonoidHom.map_isConj hc
  have hmix : IsMixed w := alternatingProduct_mixed (l := inl) (r := inr)
    (P := Monoid.Coprod A B) hn hmin
  have hw : ¬ IsProperPower w := by
    intro hy
    apply hp
    rw [← heq]
    exact hy.map e.toMonoidHom
  have ha := (isHereditarilyHughesFreeEmbeddable_freeGroup ι A).1
  have hb := (isHereditarilyHughesFreeEmbeddable_freeGroup ι B).1
  obtain ⟨⟨⟨hl, hr⟩, _⟩, hg⟩ := h A B w ha hb hmix hw
  have hu (x : A × B) (h : x ∈ L) :
      p (inl x.1) ≠ 1 ∧ p (inr x.2) ≠ 1 := by
    obtain ⟨h₁, h₂⟩ := hx x h
    constructor
    · intro he
      apply h₁
      apply hl
      rw [map_one]
      exact he
    intro he
    apply h₂
    apply hr
    rw [map_one]
    exact he
  have hd := distinct_prefixes_of_factor_injections
    (fun A B _ _ w ha hb hm hp => (h A B w ha hb hm hp).1.1)
    isAmalgam_coprod p QuotientGroup.mk_surjective hg L (QuotientGroup.ker_mk' _) hu
  obtain ⟨d, _, hd', _⟩ := exists_equiv_relator e w
  have ht : ∀ x, d (p x) = QuotientGroup.mk' (Subgroup.normalClosure {e w}) (e x) := hd'
  have hq (x y) (hexy : q (e x) = q (e y)) : p x = p y := by
    apply d.injective
    rw [ht, ht]
    unfold w
    rw [heq]
    exact hexy
  let f (z : ℕ × Bool) := p (e.symm (letterPrefix t L z))
  have hi : Set.InjOn f ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool)) := by
    refine injOn_of_alternatingEdges inl inr p L f hd ?_
    intro i hi b
    apply congrArg p
    apply e.injective
    rw [e.apply_symm_apply]
    cases b
    · change letterProduct t (L.take i) * firstSyllable t L i =
        e (coprodWord (L.take i) * inl L[i].1)
      rw [map_mul, heq, he, firstSyllable, dite_eq_left hi]
      rfl
    exact (heq _).symm
  intro x hx y hy hexy
  apply hi hx hy
  apply hq
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact hexy

end B0192
