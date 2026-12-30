module

public import B0192.GraphRing.Amalgamation

public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B : Type u} [Group A] [Group B]

theorem isAmalgam_coprod :
    IsAmalgam (inl : A →* Monoid.Coprod A B) inr 1 1 := by
  refine ⟨by rw [map_one, map_one], ?_, ?_⟩
  · intro P hl hr hm g
    exact Monoid.Coprod.induction_on g hl hr hm
  · intro H _ p q _
    exact ⟨lift p q, fun _ => rfl, fun _ => rfl⟩

theorem isHughesFreeEmbeddable_coprod
    (ha : IsHughesFreeEmbeddable A) (hb : IsHughesFreeEmbeddable B) :
    IsHughesFreeEmbeddable (Monoid.Coprod A B) :=
  isAmalgam_coprod.embeddable inl_injective inr_injective ha hb

theorem isHereditarilyHughesFreeEmbeddable_coprod
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hb : IsHereditarilyHughesFreeEmbeddable B) :
    IsHereditarilyHughesFreeEmbeddable (Monoid.Coprod A B) :=
  isAmalgam_coprod.hereditarily_embeddable inl_injective inr_injective ha hb

theorem isHughesFreeEmbeddable_of_two_syllables
    (ha : IsHughesFreeEmbeddable A) (hb : IsHughesFreeEmbeddable B)
    {w : Monoid.Coprod A B} {a : A} {b : B} (h₁ : a ≠ 1) (h₂ : b ≠ 1)
    (hw : IsConj w (inl a * inr b)) :
    IsHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
  have he : Subgroup.normalClosure {inl a * (inr b⁻¹)⁻¹} = Subgroup.normalClosure {w} := by
    rw [map_inv, inv_inv]
    exact normalClosure_eq_of_isConj hw.symm
  exact isHughesFreeEmbeddable_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq he)
    (isHughesFreeEmbeddable_amalgamQuotient ha hb h₁ (inv_ne_one.mpr h₂))

theorem isHereditarilyHughesFreeEmbeddable_of_two_syllables
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hb : IsHereditarilyHughesFreeEmbeddable B)
    {w : Monoid.Coprod A B} {a : A} {b : B} (h₁ : a ≠ 1) (h₂ : b ≠ 1)
    (hw : IsConj w (inl a * inr b)) :
    IsHereditarilyHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
  have he : Subgroup.normalClosure {inl a * (inr b⁻¹)⁻¹} = Subgroup.normalClosure {w} := by
    rw [map_inv, inv_inv]
    exact normalClosure_eq_of_isConj hw.symm
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq he)
    (isHereditarilyHughesFreeEmbeddable_amalgamQuotient ha hb h₁ (inv_ne_one.mpr h₂))

end B0192
