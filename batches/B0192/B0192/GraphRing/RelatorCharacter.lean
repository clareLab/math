module

public import B0192.GraphRing.AlternatingProduct
public import B0192.GraphRing.VirtualCharacter

public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G : Type u} [Group A] [Group B] [Group G]

theorem exists_character_annihilating (α β : G →* Multiplicative ℤ) (x y : G)
    (hx : α x ≠ 1) (hy : α y = 1) (hb : β y ≠ 1) (w : G) :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ ∧ χ w = 1 := by
  by_cases ha : α w = 1
  · obtain ⟨χ, hχ, he⟩ := exists_surjective_same_kernel α x hx
    exact ⟨χ, hχ, (he w).mp ha⟩
  let a := (α w).toAdd
  let b := (β w).toAdd
  let f : G →* Multiplicative ℤ := MonoidHom.mk'
    (fun z => α z ^ b * (β z ^ a)⁻¹) (by
      intro g h
      rw [map_mul, map_mul, mul_zpow, mul_zpow, mul_inv]
      ac_rfl)
  have he (z) : (f z).toAdd = b * (α z).toAdd + -(a * (β z).toAdd) := by
    change (α z ^ b * (β z ^ a)⁻¹).toAdd = _
    rw [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
  have hn : f y ≠ 1 := by
    intro hy'
    have h := he y
    rw [hy, hy', toAdd_one, mul_zero, zero_add, eq_neg_iff_add_eq_zero, zero_add] at h
    rcases mul_eq_zero.mp h with h | h
    · exact ha (congrArg Multiplicative.ofAdd h)
    exact hb (congrArg Multiplicative.ofAdd h)
  obtain ⟨χ, hχ, hk⟩ := exists_surjective_same_kernel f y hn
  refine ⟨χ, hχ, (hk w).mp (Multiplicative.toAdd.injective ?_)⟩
  rw [he, toAdd_one]
  exact (congrArg (fun z => z + -(a * b)) (mul_comm b a)).trans (add_neg_cancel _)

theorem exists_character_of_generators (h : IsLocallyIndicable G)
    (s : Set G) (hf : s.Finite) (hs : Subgroup.closure s = ⊤)
    (hn : ∃ g ∈ s, g ≠ 1) :
    ∃ (χ : G →* Multiplicative ℤ) (g : G), χ g ≠ 1 := by
  obtain ⟨g, hg, hne⟩ := hn
  have ht : (⊤ : Subgroup G) ≠ ⊥ := by
    intro he
    exact hne (Subgroup.mem_bot.mp (show g ∈ (⊥ : Subgroup G) by
      rw [← he, ← hs]
      exact Subgroup.subset_closure hg))
  obtain ⟨χ, hχ⟩ := h ⊤ ht ((Subgroup.fg_iff _).mpr ⟨s, hs, hf⟩)
  obtain ⟨x, hx⟩ := hχ (Multiplicative.ofAdd 1)
  refine ⟨χ.comp Subgroup.topEquiv.symm.toMonoidHom, x.val, ?_⟩
  change χ x ≠ 1
  rw [hx, ne_eq, ofAdd_eq_one]
  exact one_ne_zero

theorem exists_coprod_character (α : A →* Multiplicative ℤ) (β : B →* Multiplicative ℤ)
    {x : A} {y : B} (hx : α x ≠ 1) (hy : β y ≠ 1) (w : Monoid.Coprod A B) :
    ∃ χ : Monoid.Coprod A B →* Multiplicative ℤ, Function.Surjective χ ∧ χ w = 1 :=
  exists_character_annihilating (lift α 1) (lift 1 β) (inl x) (inr y) hx rfl hy w

theorem exists_quotient_character {w : G} (χ : G →* Multiplicative ℤ)
    (hs : Function.Surjective χ) (hw : χ w = 1) :
    ∃ ψ : G ⧸ Subgroup.normalClosure {w} →* Multiplicative ℤ,
      Function.Surjective ψ ∧ ∀ g, ψ (QuotientGroup.mk g) = χ g := by
  have hk : Subgroup.normalClosure {w} ≤ χ.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr hw))
  refine ⟨QuotientGroup.lift _ χ hk, fun y => ?_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := hs y
  exact ⟨QuotientGroup.mk x, hx⟩

end B0192
