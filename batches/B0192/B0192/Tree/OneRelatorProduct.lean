module

public import B0192.Tree.PeriodQuotient
public import B0192.Tree.CosetPeriod
public import B0192.GraphRing.FiniteFactors

public section

namespace B0192

open Monoid.Coprod MulAction

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]

theorem IsAmalgam.locallyIndicable_quotient {l : A →* P} {r : B →* P}
    (h : IsAmalgam l r 1 1) (hi : Function.Injective l) (hj : Function.Injective r)
    (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
    {w : P} (hl : ∀ a, ¬ IsConj w (l a)) (hr : ∀ b, ¬ IsConj w (r b))
    (hp : ∀ z : P, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) :
    IsLocallyIndicable (P ⧸ Subgroup.normalClosure {w}) ∧
      ∀ g ∈ Subgroup.normalClosure {w}, (∃ v : h.tree.V, g • v = v) → g = 1 := by
  have hL : IsLocallyIndicable l.range := isLocallyIndicable_of_injective
    (MonoidHom.ofInjective hi).symm.toMonoidHom (MonoidHom.ofInjective hi).symm.injective ha
  have hR : IsLocallyIndicable r.range := isLocallyIndicable_of_injective
    (MonoidHom.ofInjective hj).symm.toMonoidHom (MonoidHom.ofInjective hj).symm.injective hb
  have hg := cosetTree_locallyIndicable h.isTree hL hR (by rw [h.intersection]; infer_instance)
  obtain ⟨L, hc, hn, he, _⟩ := h.exists_cyclically_reduced hl hr
  have ht (x) (hx : x ∈ L) : l x.1 ≠ 1 ∧ r x.2 ≠ 1 :=
    ⟨fun h => (he x hx).1 (hi (h.trans (map_one l).symm)),
      fun h => (he x hx).2 (hj (h.trans (map_one r).symm))⟩
  obtain ⟨S, hs, hu⟩ := h.exists_coset_period L (List.length_pos_iff.mp hn) ht
  obtain ⟨hl', hn'⟩ := hu.quotient hs hg (nonpower_of_isConj hc hp)
  let e := QuotientGroup.quotientMulEquivOfEq (normalClosure_eq_of_isConj hc)
  refine ⟨isLocallyIndicable_of_injective e.toMonoidHom e.injective hl', ?_⟩
  rw [normalClosure_eq_of_isConj hc]
  exact hn'

theorem oneRelatorProduct_locallyIndicable (ha : IsLocallyIndicable A)
    (hb : IsLocallyIndicable B) {w : Monoid.Coprod A B} (hm : IsMixed w)
    (hp : ¬ IsProperPower w) :
    HasFactorInjections w ∧
      IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
  obtain ⟨hg, hk⟩ := isAmalgam_coprod.locallyIndicable_quotient inl_injective inr_injective
    ha hb hm.1 hm.2 (fun z n hn he => hp ⟨z, n, hn, he⟩)
  let L := (inl : A →* Monoid.Coprod A B).range
  let R := (inr : B →* Monoid.Coprod A B).range
  refine ⟨⟨?_, ?_⟩, hg⟩
  · rw [← MonoidHom.ker_eq_bot_iff]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    apply (inl_injective (N := B))
    rw [map_one]
    apply hk _ ((QuotientGroup.eq_one_iff _).mp ha)
    refine ⟨leftVertex L R 1, ?_⟩
    change leftVertex L R (inl a * 1) = leftVertex L R 1
    rw [mul_one, leftVertex, leftVertex]
    exact congrArg Sum.inl (QuotientGroup.eq.mpr (by
      rw [mul_one, inv_mem_iff]; exact ⟨a, rfl⟩))
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  apply (inr_injective (M := A))
  rw [map_one]
  apply hk _ ((QuotientGroup.eq_one_iff _).mp hb)
  refine ⟨rightVertex L R 1, ?_⟩
  change rightVertex L R (inr b * 1) = rightVertex L R 1
  rw [mul_one, rightVertex, rightVertex]
  exact congrArg Sum.inr (QuotientGroup.eq.mpr (by
    rw [mul_one, inv_mem_iff]; exact ⟨b, rfl⟩))


end B0192
