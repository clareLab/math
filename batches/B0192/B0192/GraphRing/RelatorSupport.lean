module

public import B0192.GraphRing.RelatorConjugation

public section

namespace B0192

universe u

open Monoid.Coprod

theorem hasRelativeEmbedding_iff_generators :
    (∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasRelativeEmbedding w) ↔
    ∀ (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B]
      (L : List (A × B)) (χ : Monoid.Coprod A B →* Multiplicative ℤ),
      IsLocallyIndicable A → IsLocallyIndicable B → 2 ≤ L.length →
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (coprodWord L) (coprodWord M) → L.length ≤ M.length) →
      ¬ IsProperPower (coprodWord L) →
      Subgroup.closure (Prod.fst '' {x | x ∈ L}) = ⊤ →
      Subgroup.closure (Prod.snd '' {x | x ∈ L}) = ⊤ →
      Function.Surjective χ → χ (coprodWord L) = 1 →
      (∃ z ∈ edgeHeights χ L, z ≠ 0) → HasRelativeEmbedding (coprodWord L) := by
  constructor
  · intro h A B _ _ _ _ L χ ha hb hn _ hm hp _ _ _ _ _
    exact h A B _ ha hb (alternatingProduct_mixed (l := inl) (r := inr)
      (P := Monoid.Coprod A B) hn hm) hp
  intro h A B _ _ w ha hb hm hp
  apply hasRelativeEmbedding_of_alternating ha hb hm hp
  intro L _ hn he hl hw
  obtain ⟨U, V, M, hM, hu, hv, hf, hg⟩ := exists_syllable_subgroups L
  let f := coprodMap U.subtype V.subtype
  have heq : f (coprodWord M) = coprodWord L := by
    change syllableInclusion U V _ = _
    rw [syllableInclusion_word, hM]
  have hlen : M.length = L.length := by rw [← hM, List.length_map]
  have hlen' : 2 ≤ M.length := hlen.symm ▸ hn
  have hx (x : U × V) (h : x ∈ M) : x.1 ≠ 1 ∧ x.2 ≠ 1 := by
    have hh := he (x.1.val, x.2.val) (by rw [← hM]; exact List.mem_map.mpr ⟨x, h, rfl⟩)
    exact ⟨fun h => hh.1 (congrArg Subtype.val h), fun h => hh.2 (congrArg Subtype.val h)⟩
  have hmin (N) (hc : IsConj (coprodWord M) (coprodWord N)) : M.length ≤ N.length := by
    have ht := f.map_isConj hc
    rw [heq] at ht
    change IsConj _ (syllableInclusion U V (coprodWord N)) at ht
    rw [syllableInclusion_word] at ht
    have hh := hl _ ht
    rwa [List.length_map, ← hlen] at hh
  have hp' : ¬ IsProperPower (coprodWord M) := by
    intro ht
    apply hw
    rw [← heq]
    exact ht.map f
  have hU := isLocallyIndicable_of_injective U.subtype U.subtype_injective ha
  have hV := isLocallyIndicable_of_injective V.subtype V.subtype_injective hb
  obtain ⟨χ, hs, hχ, hz⟩ := exists_separating_character M hU hV hu hv (by omega) hx
  let _ : IsMulFG U := hf
  let _ : IsMulFG V := hg
  have hh := h U V M χ hU hV hlen' hx hmin hp' hu hv hs hχ hz
  rw [← heq]
  exact hh.map U.subtype V.subtype U.subtype_injective V.subtype_injective

end B0192
