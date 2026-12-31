module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open Multiplicative

theorem tame_lifts : Statements.TameLifts := by
  intro G E A _ _ _ π κ s w _ _ ker central sec fac φ τ q rel ann x y hx hy
  let t (a : A) (g : G) := κ (ofAdd a) * s g
  have lift (z : E) (g : G) (hz : π z = g) : ∃ a : A, z = t a g := by
    obtain ⟨a, ha⟩ := ker (z * (s g)⁻¹) (by rw [map_mul, map_inv, hz, sec, mul_inv_cancel])
    exact ⟨toAdd a, by
      unfold t
      rw [ofAdd_toAdd, ← ha, inv_mul_cancel_right]⟩
  have prod (a b : A) (g h : G) : t a g * t b h = t (a + b + w g h) (g * h) := by
    unfold t
    rw [← mul_assoc, mul_assoc (κ _), ← central _ (s g), ← mul_assoc, mul_assoc,
      fac, ← mul_assoc, ofAdd_add, ofAdd_add, map_mul, map_mul]
  obtain ⟨a, ha⟩ := lift x τ hx
  obtain ⟨b, hb⟩ := lift y φ hy
  have power (n : ℕ) : x ^ (n + 1) = t ((n + 1) • a +
      ∑ i ∈ Finset.range n, w (τ ^ (i + 1)) τ) (τ ^ (n + 1)) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ x (n + 1), ih, ha, prod, pow_succ τ (n + 1), Finset.sum_range_succ,
        succ_nsmul a (n + 1)]
      congr 1
      abel
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc _ (x ^ _) y,
    power, ha, hb, prod, prod, rel, succ_nsmul, ann, zero_add]
  unfold t
  rw [← mul_assoc, ← map_mul, ← ofAdd_add]
  congr 3
  unfold tameError
  abel

end B0198.RamifiedCharacters
