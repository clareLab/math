module

public import B0192.Tree.Amalgamation
public import B0192.CrossedProduct.CyclicSubgroup
public import Mathlib.GroupTheory.PushoutI

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B : Type u} [Group A] [Group B]

theorem injective_zpowersHom_of_locallyIndicable (ha : IsLocallyIndicable A)
    {a : A} (hn : a ≠ 1) : Function.Injective (zpowersHom A a) := by
  let L := Subgroup.zpowers a
  have hf : L.FG :=
    (Subgroup.fg_iff _).mpr ⟨{a}, (Subgroup.zpowers_eq_closure _).symm, Set.finite_singleton _⟩
  obtain ⟨χ, hχ⟩ := ha L (mt Subgroup.zpowers_eq_bot.mp hn) hf
  let x : L := ⟨a, Subgroup.mem_zpowers _⟩
  have hc : (χ x).toAdd ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := hχ (Multiplicative.ofAdd 1)
    obtain ⟨n, he⟩ := Subgroup.mem_zpowers_iff.mp y.2
    have hh : x ^ n = y := Subtype.ext (by rw [Subgroup.coe_zpow]; exact he)
    rw [← hh, map_zpow] at hy
    have ht := congrArg Multiplicative.toAdd hy
    rw [toAdd_zpow, hz, smul_zero, toAdd_ofAdd] at ht
    exact zero_ne_one ht
  intro m n he
  have hh : x ^ m.toAdd = x ^ n.toAdd := Subtype.ext (by
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow]
    exact he)
  have ht := congrArg (fun z => (χ z).toAdd) hh
  change (χ (x ^ m.toAdd)).toAdd = (χ (x ^ n.toAdd)).toAdd at ht
  rw [map_zpow χ, map_zpow χ, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul] at ht
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ hc ht)

abbrev AmalgamQuotient (a : A) (b : B) :=
  Monoid.Coprod A B ⧸ Subgroup.normalClosure {inl a * (inr b)⁻¹}

def amalgamMap (a : A) (b : B) : Monoid.Coprod A B →* AmalgamQuotient a b :=
  QuotientGroup.mk' _

theorem isAmalgam_quotient (a : A) (b : B) :
    IsAmalgam ((amalgamMap a b).comp inl) ((amalgamMap a b).comp inr) a b := by
  let q := amalgamMap a b
  constructor
  · have he : q (inl a * (inr b)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [map_mul, map_inv, mul_inv_eq_one] at he
    exact he
  · intro P hl hr hm g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    change P (q x)
    induction x using Monoid.Coprod.induction_on with
    | inl x => exact hl x
    | inr y => exact hr y
    | mul x y hx hy => rw [map_mul]; exact hm _ _ hx hy
  intro H _ p r he
  have hh : Subgroup.normalClosure {inl a * (inr b)⁻¹} ≤ (lift p r).ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change lift p r (inl a * (inr b)⁻¹) = 1
    rw [map_mul, map_inv, lift_apply_inl, lift_apply_inr, he, mul_inv_cancel]
  exact ⟨QuotientGroup.lift _ _ hh, fun _ => rfl, fun _ => rfl⟩

theorem exists_pushout_embeddings {D : Bool → Type u} [∀ i, Group (D i)]
    (f : ∀ i, Multiplicative ℤ →* D i) (hf : ∀ i, Function.Injective (f i)) :
    ∃ (C : Type u) (_ : Group C) (l : D false →* C) (r : D true →* C),
      Function.Injective l ∧ Function.Injective r ∧ ∀ z, l (f false z) = r (f true z) := by
  refine ⟨Monoid.PushoutI f, inferInstance, Monoid.PushoutI.of (φ := f) false,
    Monoid.PushoutI.of (φ := f) true, Monoid.PushoutI.of_injective hf false,
    Monoid.PushoutI.of_injective hf true, fun z => ?_⟩
  exact (Monoid.PushoutI.of_apply_eq_base f false z).trans
    (Monoid.PushoutI.of_apply_eq_base f true z).symm

theorem injective_amalgamMap (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
    {a : A} {b : B} (h₁ : a ≠ 1) (h₂ : b ≠ 1) :
    Function.Injective ((amalgamMap a b).comp (inl : A →* Monoid.Coprod A B)) ∧
    Function.Injective ((amalgamMap a b).comp (inr : B →* Monoid.Coprod A B)) := by
  let D : Bool → Type u := Bool.rec (motive := fun _ => Type u) A B
  let _ : ∀ i, Group (D i) := Bool.rec (motive := fun i => Group (D i))
    (inferInstance : Group A) (inferInstance : Group B)
  let f : ∀ i, Multiplicative ℤ →* D i := Bool.rec
    (motive := fun i => Multiplicative ℤ →* D i) (zpowersHom A a) (zpowersHom B b)
  have hf : ∀ i, Function.Injective (f i) := by
    rintro (_ | _)
    · exact injective_zpowersHom_of_locallyIndicable ha h₁
    · exact injective_zpowersHom_of_locallyIndicable hb h₂
  obtain ⟨C, hC, l₀, r₀, hl, hr, h⟩ := exists_pushout_embeddings (D := D) f hf
  let l : A →* C := l₀
  let r : B →* C := r₀
  have he (z : Multiplicative ℤ) : l (a ^ z.toAdd) = r (b ^ z.toAdd) := h z
  have he' : l a = r b := by simpa using he (Multiplicative.ofAdd 1)
  obtain ⟨t, ht, ht'⟩ := (isAmalgam_quotient a b).lift _ l r he'
  constructor
  · intro x y h
    apply (show Function.Injective l from hl)
    exact (ht x).symm.trans ((congrArg t h).trans (ht y))
  intro x y h
  apply (show Function.Injective r from hr)
  exact (ht' x).symm.trans ((congrArg t h).trans (ht' y))

end B0192
