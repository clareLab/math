module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# The 2-adic valuation of the order of an element

`k2 g` is the exponent of `2` in the order of `g`.  This file proves the three
facts about `k2` used by the finite-order lemma:

* `k2_pow_two`: squaring lowers `k2` by one (truncated at zero);
* `k2_shear_exclusive`: for commuting `a`, `b`, at most one of the elements
  `a * b ^ (-m)` with `m` in a window of width three satisfies `k2 (a * b ^ (-m)) + 2 ≤ k2 b`;
* `eq_one_of_k2_eq_zero`: if `a` and `j * a` have odd order, `j` commutes with `a`
  and `j ^ 2 = 1`, then `j = 1`.
-/

@[expose] public section

namespace HNS

variable {G : Type*} [Group G] [Finite G]

/-- The 2-adic valuation of the order of `g`. -/
noncomputable def k2 (g : G) : ℕ := (orderOf g).factorization 2

theorem orderOf_ne_zero' (g : G) : orderOf g ≠ 0 := (orderOf_pos g).ne'

omit [Finite G] in
theorem k2_inv (g : G) : k2 g⁻¹ = k2 g := by
  rw [k2, k2, orderOf_inv]

omit [Finite G] in
theorem k2_one : k2 (1 : G) = 0 := by
  simp [k2]

/-- For commuting elements, `k2` of a product is at most the larger `k2`. -/
theorem k2_mul_le {x y : G} (h : Commute x y) : k2 (x * y) ≤ max (k2 x) (k2 y) := by
  have hdvd : orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y) := h.orderOf_mul_dvd_lcm
  have hlcm : Nat.lcm (orderOf x) (orderOf y) ≠ 0 :=
    Nat.lcm_ne_zero (orderOf_ne_zero' x) (orderOf_ne_zero' y)
  have hle := (Nat.factorization_le_iff_dvd (orderOf_ne_zero' (x * y)) hlcm).mpr hdvd 2
  rw [Nat.factorization_lcm (orderOf_ne_zero' x) (orderOf_ne_zero' y)] at hle
  simpa [k2] using hle

/-- For commuting elements with different `k2`, the product has the larger `k2`. -/
theorem k2_mul_of_lt {x y : G} (h : Commute x y) (hlt : k2 x < k2 y) :
    k2 (x * y) = k2 y := by
  apply le_antisymm
  · have := k2_mul_le h
    rwa [max_eq_right hlt.le] at this
  · have hy : y = x⁻¹ * (x * y) := by group
    have hc : Commute x⁻¹ (x * y) := ((Commute.refl x).mul_right h).inv_left
    have h2 := k2_mul_le hc
    rw [← hy, k2_inv] at h2
    rcases le_max_iff.mp h2 with h3 | h3
    · omega
    · exact h3

/-- Squaring lowers `k2` by one, truncated at zero. -/
theorem k2_pow_two (g : G) : k2 (g ^ 2) = k2 g - 1 := by
  rw [k2, k2, orderOf_pow]
  by_cases h2 : 2 ∣ orderOf g
  · have hg : Nat.gcd (orderOf g) 2 = 2 := Nat.gcd_eq_right h2
    rw [hg, Nat.factorization_div h2]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  · have hg : Nat.gcd (orderOf g) 2 = 1 := by
      have := (Nat.coprime_primes Nat.prime_two Nat.prime_two).not
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
    rw [hg, Nat.div_one, Nat.factorization_eq_zero_of_not_dvd h2]

/-- An odd power has the same `k2`. -/
theorem k2_pow_odd (g : G) {m : ℕ} (hm : Odd m) : k2 (g ^ m) = k2 g := by
  rw [k2, k2, orderOf_pow]
  have hdvd : Nat.gcd (orderOf g) m ∣ orderOf g := Nat.gcd_dvd_left _ _
  have hodd : ¬ 2 ∣ Nat.gcd (orderOf g) m := by
    intro h
    have : 2 ∣ m := h.trans (Nat.gcd_dvd_right _ _)
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr this)
  rw [Nat.factorization_div hdvd]
  simp [Nat.factorization_eq_zero_of_not_dvd hodd]

omit [Finite G] in
theorem k2_zpow (g : G) (d : ℤ) : k2 (g ^ d) = k2 (g ^ d.natAbs) := by
  rcases Int.natAbs_eq d with h | h
  · conv_lhs => rw [h, zpow_natCast]
  · conv_lhs => rw [h, zpow_neg, zpow_natCast, k2_inv]

/-- For `d ∈ {±1, ±2, ±3}`, `k2 (b ^ d)` is `k2 b` or `k2 b - 1`. -/
theorem k2_zpow_ge (b : G) {d : ℤ} (hd0 : d ≠ 0) (hd : d.natAbs ≤ 3) :
    k2 b - 1 ≤ k2 (b ^ d) := by
  rw [k2_zpow]
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  interval_cases h : d.natAbs
  · rw [pow_one]; omega
  · rw [k2_pow_two]
  · rw [k2_pow_odd b (by decide)]; omega

/-- **Shear exclusivity.**  For commuting `a`, `b` and integers `m ≠ m'` at
distance at most three, the conditions `k2 (a * b ^ (-m)) + 2 ≤ k2 b` and
`k2 (a * b ^ (-m')) + 2 ≤ k2 b` cannot both hold. -/
theorem k2_shear_exclusive {a b : G} (h : Commute a b) {m m' : ℤ} (hne : m ≠ m')
    (hd : (m - m').natAbs ≤ 3) (hm : k2 (a * b ^ (-m)) + 2 ≤ k2 b) :
    ¬ (k2 (a * b ^ (-m')) + 2 ≤ k2 b) := by
  intro hm'
  have hd0 : m - m' ≠ 0 := sub_ne_zero.mpr hne
  have hge := k2_zpow_ge b hd0 hd
  have hsplit : a * b ^ (-m') = (a * b ^ (-m)) * b ^ (m - m') := by
    rw [mul_assoc, ← zpow_add]
    congr 2
    ring
  have hc : Commute (a * b ^ (-m)) (b ^ (m - m')) :=
    (h.zpow_right _).mul_left (Commute.zpow_zpow_self b _ _)
  have hlt : k2 (a * b ^ (-m)) < k2 (b ^ (m - m')) := by omega
  have heq := k2_mul_of_lt hc hlt
  rw [← hsplit] at heq
  omega

/-- If `a` and `j * a` have odd order, `j` commutes with `a` and `j ^ 2 = 1`,
then `j = 1`. -/
theorem eq_one_of_k2_eq_zero {a j : G} (h : Commute j a) (hj : j ^ 2 = 1)
    (ha : k2 a = 0) (hja : k2 (j * a) = 0) : j = 1 := by
  by_contra hne
  have hord : orderOf j = 2 := orderOf_eq_prime hj hne
  have hkj : k2 j = 1 := by
    rw [k2, hord]
    exact Nat.Prime.factorization_self Nat.prime_two
  have hlt : k2 a < k2 j := by omega
  have := k2_mul_of_lt h.symm hlt
  rw [← h.eq] at this
  omega

end HNS
