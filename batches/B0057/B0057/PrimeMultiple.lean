module

public import B0057.Circle.Fractions
public import B0057.Difference
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

namespace B0057

open Finset Function Statements

variable {p : ℕ} [hp : Fact p.Prime] {V G : Type} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup G]

omit hp in
theorem sum_choose_fwdDiff_iter (p : ℕ) [Module (ZMod p) V] (f : V → G) (v y : V) :
    ∑ k ∈ range (p + 1), p.choose k • (fwdDiff v)^[k] f y = f y := by
  rw [← shift_eq_sum_fwdDiff_iter v f p y, nsmul_prime_eq_zero, add_zero]

theorem fwdDiff_iter_eq_zero_of_pow_nsmul (v : V) (j : ℕ) (g : V → G)
    (hg : ∀ y, p ^ j • g y = 0) (y : V) : (fwdDiff v)^[j * (p - 1) + 1] g y = 0 := by
  induction j generalizing g y with
  | zero =>
    simp only [pow_zero, one_smul] at hg
    simp [fwdDiff, hg]
  | succ j ih =>
    have hp2 := hp.out.two_le
    have hg' : ∀ y, p ^ j • (p • g) y = 0 := fun y => by
      rw [Pi.smul_apply, ← mul_smul, ← pow_succ]
      exact hg y
    have h0 : fwdDiff v (p • (fwdDiff v)^[j * (p - 1)] g) = 0 := by
      funext z
      rw [← fwdDiff_iter_const_smul, ← iterate_succ_apply' (fwdDiff v)]
      exact ih (p • g) hg' z
    have hk : ∀ k, 1 ≤ k → p • (fwdDiff v)^[k] ((fwdDiff v)^[j * (p - 1)] g) = 0 := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [← fwdDiff_iter_const_smul, iterate_succ_apply, h0]
      exact iterate_fixed (by funext z; simp [fwdDiff]) k
    have hsum := sum_choose_fwdDiff_iter p ((fwdDiff v)^[j * (p - 1)] g) v y
    rw [sum_range_succ, sum_eq_single 0] at hsum
    · rw [show (j + 1) * (p - 1) + 1 = p + j * (p - 1) by rw [add_mul, one_mul]; omega,
        iterate_add_apply]
      simpa using hsum
    · intro k hkr hk0
      obtain ⟨c, hc⟩ := hp.out.dvd_choose_self hk0 (mem_range.1 hkr)
      have hky := congrFun (hk k (by omega)) y
      rw [Pi.smul_apply, Pi.zero_apply] at hky
      rw [hc, mul_comm, mul_smul, hky, smul_zero]
    · intro h
      exact absurd (mem_range.2 hp.out.pos) h

end B0057
