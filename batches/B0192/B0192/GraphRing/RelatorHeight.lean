module

public import B0192.GraphRing.RelatorCharacter
public import Mathlib.Data.List.Infix

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B : Type u} [Group A] [Group B]
  (χ : Monoid.Coprod A B →* Multiplicative ℤ) (L : List (A × B))

def edgeHeights : Set ℤ :=
  {z | ∃ S T : List (A × B), L = S ++ T ∧ z = (χ (coprodWord S)).toAdd} ∪
  {z | ∃ (S T : List (A × B)) (x : A × B), L = S ++ x :: T ∧
    z = (χ (coprodWord S * inl x.1)).toAdd}

theorem zero_mem_edgeHeights : 0 ∈ edgeHeights χ L := by
  refine Or.inl ⟨[], L, rfl, ?_⟩
  change 0 = (χ 1).toAdd
  rw [map_one, toAdd_one]

theorem finite_edgeHeights : (edgeHeights χ L).Finite := by
  let s := {S : List (A × B) | S <+: L}
  have hs : s.Finite := by
    refine (List.finite_toSet L.inits).subset ?_
    intro S h
    exact (List.mem_inits _ _).mpr h
  let t := {x : A × B | x ∈ L}
  have ht : t.Finite := List.finite_toSet L
  apply Set.Finite.union
  · apply (hs.image (fun S => (χ (coprodWord S)).toAdd)).subset
    rintro z ⟨S, T, h, rfl⟩
    exact ⟨S, ⟨T, h.symm⟩, rfl⟩
  apply ((hs.prod ht).image
    (fun p => (χ (coprodWord p.1 * inl p.2.1)).toAdd)).subset
  rintro z ⟨S, T, x, h, rfl⟩
  exact ⟨(S, x), ⟨⟨x :: T, h.symm⟩, by change x ∈ L; rw [h]; simp⟩, rfl⟩

theorem edgeHeights_singleton (hz : ∀ z ∈ edgeHeights χ L, z = 0)
    (x : A × B) (hx : x ∈ L) : χ (inl x.1) = 1 ∧ χ (inr x.2) = 1 := by
  obtain ⟨S, T, h⟩ := List.append_of_mem hx
  have ha : χ (coprodWord S) = 1 :=
    congrArg Multiplicative.ofAdd (hz _ (Or.inl ⟨S, _, h, rfl⟩))
  have hb : χ (coprodWord S * inl x.1) = 1 :=
    congrArg Multiplicative.ofAdd (hz _ (Or.inr ⟨S, T, x, h, rfl⟩))
  have hc : χ (coprodWord (S ++ [x])) = 1 := congrArg Multiplicative.ofAdd
    (hz _ (Or.inl ⟨S ++ [x], T, by rw [h, List.append_assoc]; rfl, rfl⟩))
  rw [coprodWord, alternatingProduct_append, alternatingProduct_cons,
    alternatingProduct_nil, mul_one, ← mul_assoc] at hc
  change χ (coprodWord S * inl x.1 * inr x.2) = 1 at hc
  rw [map_mul, hb, one_mul] at hc
  rw [map_mul, ha, one_mul] at hb
  exact ⟨hb, hc⟩

theorem exists_nonzero_edgeHeight (hs : Function.Surjective χ)
    (ha : Subgroup.closure (Prod.fst '' {x | x ∈ L}) = ⊤)
    (hb : Subgroup.closure (Prod.snd '' {x | x ∈ L}) = ⊤) :
    ∃ z ∈ edgeHeights χ L, z ≠ 0 := by
  by_contra! hz
  have hl : (⊤ : Subgroup A) ≤ (χ.comp inl).ker := by
    rw [← ha, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (edgeHeights_singleton χ L hz x hx).1
  have hr : (⊤ : Subgroup B) ≤ (χ.comp inr).ker := by
    rw [← hb, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (edgeHeights_singleton χ L hz x hx).2
  obtain ⟨w, hw⟩ := hs (Multiplicative.ofAdd 1)
  have he : χ w = 1 := by
    clear hw
    induction w using Monoid.Coprod.induction_on with
    | inl a => exact hl (Subgroup.mem_top a)
    | inr b => exact hr (Subgroup.mem_top b)
    | mul a b hx hy => rw [map_mul, hx, hy, mul_one]
  rw [hw, ofAdd_eq_one] at he
  exact one_ne_zero he

theorem exists_separating_character (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B)
    (ha : Subgroup.closure (Prod.fst '' {x | x ∈ L}) = ⊤)
    (hb : Subgroup.closure (Prod.snd '' {x | x ∈ L}) = ⊤)
    (hn : 0 < L.length) (he : ∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) :
    ∃ f : Monoid.Coprod A B →* Multiplicative ℤ, Function.Surjective f ∧
      f (coprodWord L) = 1 ∧ ∃ z ∈ edgeHeights f L, z ≠ 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hn
  have hf : {x | x ∈ L}.Finite := List.finite_toSet L
  obtain ⟨α, a, hα⟩ := exists_character_of_generators hA _ (hf.image Prod.fst) ha
    ⟨_, ⟨x, hx, rfl⟩, (he x hx).1⟩
  obtain ⟨β, b, hβ⟩ := exists_character_of_generators hB _ (hf.image Prod.snd) hb
    ⟨_, ⟨x, hx, rfl⟩, (he x hx).2⟩
  obtain ⟨f, hs, hw⟩ := exists_coprod_character α β hα hβ (coprodWord L)
  exact ⟨f, hs, hw, exists_nonzero_edgeHeight f L hs ha hb⟩

end B0192
