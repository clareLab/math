module

public import B0198.Sums.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma average_product {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] (f : X × Y → R) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← expect_product, univ_product_univ]

lemma average_swap {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] (f : X → Y → R) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 y, 𝔼 x, f x y := expect_comm _ _ _

lemma average_re (f : X → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum,
    div_eq_mul_inv]

lemma average_conj (f : X → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp [Fintype.expect_eq_sum_div_card]

lemma average_square (f : X → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 = 𝔼 x, 𝔼 y, (f x * conj (f y)).re := by
  simp_rw [← average_re, ← Fintype.expect_mul_expect, ← average_conj, Complex.mul_conj']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma square_average [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa [Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))

lemma power_average [Nonempty X] (f : X → ℝ) (n : ℕ) :
    (𝔼 x, f x) ^ (2 ^ n) ≤ 𝔼 x, f x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using square_average f
    | succ m =>
      have h : 0 ≤ (𝔼 x, f x) ^ (2 ^ (m + 1)) := by
        rw [pow_succ, pow_mul]
        exact sq_nonneg _
      simp only [pow_succ _ (m + 1), pow_mul]
      exact (pow_le_pow_left₀ h ih 2).trans (square_average _)

lemma power_two_averages [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) (n : ℕ) :
    (𝔼 x, 𝔼 y, f x y) ^ (2 ^ n) ≤ 𝔼 x, 𝔼 y, f x y ^ (2 ^ n) :=
  (power_average _ n).trans (expect_le_expect fun x _ => power_average (f x) n)

lemma copy_bound [Nonempty Y] (D : X → Y → ℂ) (w : Y → ℂ) (hw : ∀ y, ‖w y‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, w y * D x y‖ ^ 2 ≤
      𝔼 x, 𝔼 z, (𝔼 y, D x y * conj (D z y)).re := by
  rw [average_swap]
  simp_rw [← mul_expect]
  have h : ‖𝔼 y, w y * 𝔼 x, D x y‖ ≤ 𝔼 y, ‖𝔼 x, D x y‖ := by
    refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw y)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((square_average _).trans ?_)
  simp_rw [average_square, average_re]
  rw [average_swap]
  exact le_of_eq (expect_congr rfl fun _ _ => average_swap _)

end B0198.Sums
