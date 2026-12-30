module

public import B0192.GraphRing.FiniteFactors
public import B0192.GraphRing.SyllableSubgroup

public section

namespace B0192

universe u

open Monoid.Coprod

theorem oneRelatorProduct_iff_fg :
    (∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasFactorInjections w ∧ HasRelativeCombination w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) ↔
    ∀ (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasFactorInjections w ∧ HasRelativeCombination w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
  refine ⟨fun h A B _ _ _ _ => h A B, ?_⟩
  intro h A B _ _ w ha hb hm hp
  have hc (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V)
      (hu : U.FG) (hv : V.FG) (he : coprodMap U.subtype V.subtype v = w) :
      HasFactorInjections v ∧ HasRelativeCombination v ∧
        IsLocallyIndicable (Monoid.Coprod U V ⧸ Subgroup.normalClosure {v}) := by
    let _ : IsMulFG U := hu
    let _ : IsMulFG V := hv
    apply h U V v (isLocallyIndicable_of_injective U.subtype U.subtype_injective ha)
      (isLocallyIndicable_of_injective V.subtype V.subtype_injective hb)
    · apply isMixed_of_coprodMap U.subtype V.subtype
      rwa [he]
    intro hx
    apply hp
    rw [← he]
    exact hx.map _
  obtain ⟨hi, hr⟩ := hasRelativeCombination_of_fg_factors w (by
    intro U V v hu hv he
    obtain ⟨hi, hr, _⟩ := hc U V v hu hv he
    exact ⟨hi, hr⟩)
  refine ⟨hi, hr, isLocallyIndicable_of_fg_factors w ?_⟩
  intro U V v hu hv he
  obtain ⟨hi, _, hg⟩ := hc U V v hu hv he
  exact ⟨hi, hg⟩

theorem oneRelatorProduct_of_fg
    (h : ∀ (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B]
      (w : Monoid.Coprod A B), IsLocallyIndicable A → IsLocallyIndicable B →
      IsMixed w → ¬ IsProperPower w → HasFactorInjections w ∧ HasRelativeCombination w ∧
        IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) :
    OneRelatorProductEmbedding.{u} ∧ OneRelatorProductHereditary.{u} ∧
      OneRelatorEmbedding.{u} := by
  have ht := oneRelatorProduct_iff_fg.mpr h
  have hh : OneRelatorProductHereditary.{u} := by
    intro A B _ _ w ha hb hl hr hp
    have hu := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)
    have hv := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hb ⊤)
    obtain ⟨hi, hc, hg⟩ := ht A B w hu.1 hv.1 ⟨hl, hr⟩
      (by rintro ⟨y, n, hn, he⟩; exact hp y n hn he)
    exact RelativeCombination.hereditarily_embeddable hc hi.1 hi.2 hg ha hb
  refine ⟨?_, hh, oneRelatorEmbedding_of_productHereditary hh⟩
  intro A B _ _ w ha hb hl hr hp
  obtain ⟨hi, hc, hg⟩ := ht A B w ha.1 hb.1 ⟨hl, hr⟩
    (by rintro ⟨y, n, hn, he⟩; exact hp y n hn he)
  exact RelativeCombination.embeddable hc hi.1 hi.2 hg ha hb

end B0192
