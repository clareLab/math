module

public import B0192.CrossedProduct.RelatorProduct
public import B0192.Tree.FourPrefixes

public section

namespace B0192

universe u

open Monoid.Coprod

variable {ι : Type u}

theorem injOn_letterPrefix_of_two_pairs (t : ι) (L : List (letterPairs t))
    (hn : L.length = 2) (hx : ∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1)
    (hi : HasFactorInjections (coprodWord L)) :
    Set.InjOn (QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L}) ∘
      letterPrefix t L) ↑(Finset.range L.length ×ˢ (Finset.univ : Finset Bool)) := by
  let l := (letterSubgroup {t}).subtype
  let r := (complementarySubgroup t).subtype
  let q := QuotientGroup.mk' (Subgroup.normalClosure {letterProduct t L})
  have h := isAmalgam_letterSubgroup {t}
  obtain ⟨e, he, hf, he'⟩ := h.exists_coprod_equiv
  obtain ⟨d, _, hd, _⟩ := exists_equiv_relator e (coprodWord L)
  have heq : letterProduct t L = e (coprodWord L) := (he' L).symm
  have hl : Function.Injective (q.comp l) := by
    unfold q
    rw [heq]
    intro x y hexy
    apply hi.1
    apply d.injective
    change d (relatorProjection _ (inl x)) = d (relatorProjection _ (inl y))
    unfold relatorProjection
    rw [hd, hd, he, he]
    exact hexy
  have hr : Function.Injective (q.comp r) := by
    unfold q
    rw [heq]
    intro x y hexy
    apply hi.2
    apply d.injective
    change d (relatorProjection _ (inr x)) = d (relatorProjection _ (inr y))
    unfold relatorProjection
    rw [hd, hd, hf, hf]
    exact hexy
  obtain ⟨x, y, heL⟩ := List.length_eq_two.mp hn
  have ha := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup {t})).1
  have hb := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (complementarySubgroup t)).1
  have h1 := hx x (by rw [heL]; simp)
  have h2 := hx y (by rw [heL]; simp)
  have hw : letterProduct t L = l x.1 * r x.2 * (l y.1 * r y.2) := by
    rw [heL, letterProduct, alternatingProduct_cons, alternatingProduct_cons,
      alternatingProduct_nil, mul_one]
  rw [hn]
  apply h.four_prefixes q hl hr ha hb h1.1 h1.2 h2.1 h2.2
  · rw [← hw]
    exact QuotientGroup.ker_mk' _
  · change q (letterPrefix t L (0, false)) = q (l x.1)
    apply congrArg q
    rw [heL]
    simp [letterPrefix, syllablePrefix, firstSyllable, letterProduct, alternatingProduct, l]
  · change q (letterPrefix t L (0, true)) = q (l x.1) * q (r x.2)
    rw [← map_mul]
    apply congrArg q
    rw [heL]
    simp [letterPrefix, syllablePrefix, letterProduct, alternatingProduct, l, r]
  · change q (letterPrefix t L (1, false)) = q (l x.1) * q (r x.2) * q (l y.1)
    rw [← map_mul, ← map_mul]
    apply congrArg q
    rw [heL]
    simp [letterPrefix, syllablePrefix, firstSyllable, letterProduct, alternatingProduct, l, r]
  · change q (letterProduct t (L.take 2)) = 1
    rw [List.take_of_length_le hn.le]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

end B0192
