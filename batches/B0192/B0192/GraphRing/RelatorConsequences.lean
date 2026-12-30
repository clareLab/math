module

public import B0192.CrossedProduct.RelatorCoherence

public section

namespace B0192

universe u

theorem oneRelatorConsequences
    (h : ∀ (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B]
      (w : Monoid.Coprod A B), IsLocallyIndicable A → IsLocallyIndicable B →
      IsMixed w → ¬ IsProperPower w → HasRelativeEmbedding w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) :
    OneRelatorProductEmbedding.{u} ∧ OneRelatorProductHereditary.{u} ∧
      OneRelatorEmbedding.{u} ∧ OneRelatorCoherence.{u} := by
  have hp (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B]
      (w : Monoid.Coprod A B) (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
      (hm : IsMixed w) (hn : ¬ IsProperPower w) :
      HasFactorInjections w ∧ HasRelativeCombination w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
    obtain ⟨⟨hi, hc, _⟩, hg⟩ := h A B w ha hb hm hn
    exact ⟨hi, hc, hg⟩
  obtain ⟨hf, hg, hh⟩ := oneRelatorProduct_of_fg hp
  refine ⟨hf, hg, hh, oneRelatorCoherence_of_relativeEmbedding ?_⟩
  intro A B _ _ w ha hb hm hn
  refine ⟨hasRelativeEmbedding_iff_generators.mpr ?_ A B w ha hb hm hn,
    (oneRelatorProduct_iff_fg.mpr hp A B w ha hb hm hn).2.2⟩
  intro C D _ _ _ _ L χ hc hd hl _ hmin hpow _ _ _ _ _
  have hx : IsMixed (coprodWord L) :=
    alternatingProduct_mixed (l := Monoid.Coprod.inl) (r := Monoid.Coprod.inr)
      (P := Monoid.Coprod C D) hl hmin
  exact (h C D _ hc hd hx hpow).1


end B0192
