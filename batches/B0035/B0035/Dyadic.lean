module

public import B0035.Defs
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

theorem sum_range_pow_two (K : ℕ) : ∑ k ∈ range K, 2 ^ k + 1 = 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_pow_two_lt (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (hS : ∀ k ∈ S, 2 ^ k < m) :
    ∑ k ∈ S, 2 ^ k < 2 * m := by
  have hsub : S ⊆ range (Nat.log 2 m + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by norm_num) (hS k hk).le
  have h1 : ∑ k ∈ S, 2 ^ k ≤ ∑ k ∈ range (Nat.log 2 m + 1), 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  have h2 := sum_range_pow_two (Nat.log 2 m + 1)
  have h3 := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  rw [pow_succ] at h2
  omega

theorem inner_le (t e A : ℤ) (k1 k2 : ℕ) (h2392 : 2392 ≤ (2 : ℤ) ^ k1)
    (hA : (2 : ℤ) ^ (k2 + 1) ≤ A) (hR : 2 * min t A ≤ e + 2392) (he : 0 ≤ e) :
    ∑ k ∈ Icc k1 k2, (if t ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k) ≤ 2 * e := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  set S := (Icc k1 k2).filter (fun k => ¬ t ≤ (2 : ℤ) ^ k) with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨k0, hk0⟩
  · rw [hS, Finset.sum_empty]; linarith
  · rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hk0
    have hk2pow : ∀ k, k ≤ k2 → (2 : ℤ) ^ k < A := fun k hk => by
      have h1 : (2 : ℤ) ^ k ≤ 2 ^ k2 := pow_le_pow_right₀ (by norm_num) hk
      have h2 : (2 : ℤ) ^ (k2 + 1) = 2 * 2 ^ k2 := by rw [pow_succ]; ring
      have h3 : (0 : ℤ) < 2 ^ k2 := by positivity
      linarith
    have hk01 : (2 : ℤ) ^ k1 ≤ 2 ^ k0 := pow_le_pow_right₀ (by norm_num) hk0.1.1
    have ht : 2392 < t := by linarith [lt_of_not_ge hk0.2]
    have hA' : 2392 < A := by linarith [hk2pow k1 (hk0.1.1.trans hk0.1.2)]
    have hmin : 2392 < min t A := lt_min ht hA'
    have hm : min t A < e := by linarith
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = min t A :=
      ⟨(min t A).toNat, Int.toNat_of_nonneg (by linarith)⟩
    have hS : ∀ k ∈ S, 2 ^ k < M := by
      intro k hk
      rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hk
      have : (2 : ℤ) ^ k < M := by rw [hM]; exact lt_min (lt_of_not_ge hk.2) (hk2pow k hk.1.2)
      exact_mod_cast this
    have hMpos : 1 ≤ M := by
      have : (1 : ℤ) ≤ M := by rw [hM]; linarith
      exact_mod_cast this
    have hgeo := sum_pow_two_lt M hMpos S hS
    have hgeo' : ∑ k ∈ S, (2 : ℤ) ^ k < 2 * M := by exact_mod_cast hgeo
    linarith

end B0035
