module

public import SelbergOrthogonality.ShortPrimes.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Finset Real ArithmeticFunction MeasureTheory Chebyshev Filter

namespace Selberg.ShortPrimes

theorem sqrt_two_mul_le {y : ℝ} (hy : 0 ≤ y) : √(2 * y) ≤ 2 * √y := by
  have h1 : √(2 * y) ≤ √(4 * y) := Real.sqrt_le_sqrt (by linarith)
  have h2 : √(4 * y) = 2 * √y := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  linarith

theorem sum_primesLE_split {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE n, f p =
      ∑ p ∈ Nat.primesLE m, f p + ∑ p ∈ (Ioc m n).filter Nat.Prime, f p := by
  have h : Nat.primesLE n = Nat.primesLE m ∪ (Ioc m n).filter Nat.Prime := by
    ext p
    simp only [mem_union, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : p ≤ m
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h2, h3⟩
  rw [h, sum_union]
  rw [disjoint_left]
  intro p hp hq
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc] at hp hq
  omega

theorem theta_bound_of
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * (√t * Real.log (t + 2) ^ 2 + 1) := by
  obtain ⟨A, hA⟩ := hP
  obtain ⟨C₂, hC₂⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨max A 0 + 3 * |C₂|, by positivity, fun t ht => ?_⟩
  have e1 := hA t ht
  have e2 := hC₂ t
  have e3 := theta_le_psi t
  have hl2 := Real.log_two_gt_d9
  have hl : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlsq : 1 ≤ 3 * Real.log (t + 2) ^ 2 := by nlinarith
  have hst := Real.sqrt_nonneg t
  have hbr : 0 ≤ √t * Real.log (t + 2) ^ 2 + 1 := by positivity
  have k1 : A * (√t * Real.log (t + 2) ^ 2 + 1) ≤ max A 0 * (√t * Real.log (t + 2) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hbr
  have k2 : C₂ * √t ≤ |C₂| * √t := mul_le_mul_of_nonneg_right (le_abs_self _) hst
  have k3 : √t ≤ 3 * (√t * Real.log (t + 2) ^ 2 + 1) := by nlinarith
  have k4 := mul_le_mul_of_nonneg_left k3 (abs_nonneg C₂)
  rw [errPsi, abs_le] at e1
  rw [abs_le]
  constructor <;> nlinarith

end Selberg.ShortPrimes
