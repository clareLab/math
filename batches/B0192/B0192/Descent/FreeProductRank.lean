module

public import B0192.Descent.Cocycles
public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

namespace B0192.crossedHomomorphisms

open Monoid.Coprod Module

universe u

variable {A B D : Type u} [Group A] [Group B] [DivisionRing D]
  (ρ : Monoid.Coprod A B →* D)

theorem restriction_surjective :
    Function.Surjective ((restriction ρ inl).prod (restriction ρ inr)) := by
  rintro ⟨d, e⟩
  let t := lift (affine _ d) (affine _ e)
  have he (g : Monoid.Coprod A B) (x : D) : t g x = t g 0 + x * ρ g⁻¹ := by
    revert x
    refine Monoid.Coprod.induction_on g ?_ ?_ ?_
    · intro a x
      rw [← map_inv]
      change d.val a + x * ρ (inl a⁻¹) = d.val a + 0 * ρ (inl a⁻¹) + x * ρ (inl a⁻¹)
      rw [zero_mul, add_zero]
    · intro b x
      rw [← map_inv]
      change e.val b + x * ρ (inr b⁻¹) = e.val b + 0 * ρ (inr b⁻¹) + x * ρ (inr b⁻¹)
      rw [zero_mul, add_zero]
    intro a b ha hb x
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha (t b x), ha (t b 0), hb x,
      mul_inv_rev, map_mul, add_mul, mul_assoc, add_assoc]
  let f : crossedHomomorphisms ρ := ⟨fun g => t g 0, by
    intro x y
    change t (x * y) 0 = t x 0 + t y 0 * ρ x⁻¹
    rw [map_mul, Equiv.Perm.mul_apply, he x (t y 0)]⟩
  refine ⟨f, Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun y => ?_))⟩
  · change d.val x + 0 * (ρ.comp inl) x⁻¹ = d.val x
    rw [zero_mul, add_zero]
  change e.val y + 0 * (ρ.comp inr) y⁻¹ = e.val y
  rw [zero_mul, add_zero]

theorem finrank_lt [Nontrivial A] [IsMulFG A] [IsMulFG B] [IsMulFG (Monoid.Coprod A B)]
    (hi : Function.Injective ρ) :
    finrank D (crossedHomomorphisms (ρ.comp inr)) < finrank D (crossedHomomorphisms ρ) := by
  have hp := positive (ρ.comp (inl : A →* Monoid.Coprod A B)) (hi.comp inl_injective)
  have hs := LinearMap.finrank_le_finrank_of_surjective (restriction_surjective ρ)
  rw [finrank_prod] at hs
  exact lt_of_lt_of_le (lt_add_of_pos_left _ hp) hs

theorem finrank_le_generators {G H : Type u} [Group G] [Group H]
    {s : Finset G} (hs : Subgroup.closure (s : Set G) = ⊤)
    (q : G →* H) (hq : Function.Surjective q) (f : H →* D) :
    finrank D (crossedHomomorphisms f) ≤ s.card := by
  classical
  have h : Subgroup.closure (↑(s.image q) : Set H) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective _ hq]
  exact (finrank_le f h).trans Finset.card_image_le

end B0192.crossedHomomorphisms
