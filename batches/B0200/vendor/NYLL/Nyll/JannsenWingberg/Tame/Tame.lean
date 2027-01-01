/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The tame relation in finite quotients

The relation `σ * τ * σ⁻¹ = τ ^ q` forces the order of the image of `τ` in
any finite quotient to be coprime to `q`. For a power of the residue prime,
this supplies the prime-to-residue-characteristic condition on tame inertia.
-/

@[expose] public section

namespace JannsenWingberg

universe u v

/-- A finite-order element conjugate to its `q`-th power has order coprime to `q`. -/
theorem orderOf_coprime_of_conj_eq_pow {G : Type u} [Group G]
    {σ τ : G} {q : ℕ} (hτ : IsOfFinOrder τ) (h : σ * τ * σ⁻¹ = τ ^ q) :
    (orderOf τ).Coprime q := by
  have horder : orderOf (τ ^ q) = orderOf τ := by
    rw [← h, ← MulAut.conj_apply]
    exact (MulAut.conj σ).orderOf_eq τ
  rw [hτ.orderOf_pow τ q] at horder
  change Nat.gcd (orderOf τ) q = 1
  apply Nat.eq_of_mul_eq_mul_left hτ.orderOf_pos
  calc
    orderOf τ * Nat.gcd (orderOf τ) q =
        (orderOf τ / Nat.gcd (orderOf τ) q) * Nat.gcd (orderOf τ) q :=
      congrArg (fun n : ℕ => n * Nat.gcd (orderOf τ) q) horder.symm
    _ = orderOf τ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    _ = orderOf τ * 1 := (Nat.mul_one _).symm

/-- In a finite image of a group satisfying the tame relation, tame inertia has
order coprime to the residue-field cardinality. -/
theorem orderOf_map_coprime_of_tame_relation {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite H] (f : G →* H)
    {σ τ : G} {q : ℕ} (h : σ * τ * σ⁻¹ = τ ^ q) :
    (orderOf (f τ)).Coprime q := by
  apply orderOf_coprime_of_conj_eq_pow (σ := f σ) (isOfFinOrder_of_finite (f τ))
  simpa only [map_mul, map_inv, map_pow] using congrArg f h

end JannsenWingberg

end
