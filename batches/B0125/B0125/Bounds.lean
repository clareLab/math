module

public import B0015.Algorithm.Search
public import B0125.Statements.Main
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0125

open B0015.Search B0015.Statements B0125.Statements

theorem powTwoAbove_eq (n : ℕ) : powTwoAbove n = 2 ^ depth n := rfl

theorem querySize_eq (n : ℕ) : querySize n = size n (depth n) := rfl

theorem powTwoAbove_bounds (n : ℕ) : n + 3 < powTwoAbove n ∧ powTwoAbove n ≤ 2 * (n + 3) :=
  depth_bounds n

theorem varCount_le {n : ℕ} {G : CNF} (h : VarsBelow n G) : varCount G ≤ n := by
  unfold varCount
  apply fold_max_le (Nat.zero_le _)
  intro x hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact h c hc l hl

theorem queryCount_le {m n : ℕ} (le : m ≤ n) : queryCount m ≤ 8 * n * (n + 3) ^ 2 := by
  have hm : powTwoAbove m ≤ 2 * (n + 3) := (powTwoAbove_bounds m).2.trans (by omega)
  have sq : 2 * powTwoAbove m ^ 2 ≤ 8 * (n + 3) ^ 2 :=
    calc 2 * powTwoAbove m ^ 2 ≤ 2 * (2 * (n + 3)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
      _ = 8 * (n + 3) ^ 2 := by ring
  have pos : 1 ≤ powTwoAbove m ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  unfold queryCount
  split_ifs with h
  · exact Nat.zero_le _
  · have ht : m - 2 * (Nat.log2 (m + 3) + 1) - 1 + 1 ≤ n := by omega
    have hv : 1 ≤ 2 * powTwoAbove m ^ 2 - 1 := by omega
    have hw : 2 * powTwoAbove m ^ 2 - 1 ≤ 8 * (n + 3) ^ 2 := by omega
    generalize m - 2 * (Nat.log2 (m + 3) + 1) - 1 = t at *
    generalize 2 * powTwoAbove m ^ 2 - 1 = v at *
    calc t * v + 1 ≤ t * v + v := by omega
      _ = (t + 1) * v := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * (8 * (n + 3) ^ 2) := Nat.mul_le_mul ht hw
      _ = 8 * n * (n + 3) ^ 2 := by ring

theorem querySize_le {m n : ℕ} (le : m ≤ n) : querySize m ≤ 8 * (n + 3) ^ 2 + 9 * n + 25 := by
  have hm : powTwoAbove m ≤ 2 * (n + 3) := (powTwoAbove_bounds m).2.trans (by omega)
  have sq : powTwoAbove m ^ 2 ≤ (2 * (n + 3)) ^ 2 := Nat.pow_le_pow_left hm 2
  have e : (2 * (n + 3)) ^ 2 = 4 * (n + 3) ^ 2 := by ring
  unfold querySize
  rw [e] at sq
  generalize powTwoAbove m ^ 2 = b at *
  generalize (n + 3) ^ 2 = x at *
  omega

theorem cubic_le (n : ℕ) : 8 * n * (n + 3) ^ 2 ≤ 16 * (n + 3) ^ 3 ∧
    8 * (n + 3) ^ 2 + 9 * n + 25 ≤ 16 * (n + 3) ^ 3 := by
  have a : 16 * (n + 3) ^ 3 = 8 * n * (n + 3) ^ 2 + 8 * (n + 6) * (n + 3) ^ 2 := by ring
  have b : 16 * (n + 3) ^ 3 =
      8 * (n + 3) ^ 2 + 9 * n + 25 + (16 * n ^ 3 + 136 * n ^ 2 + 375 * n + 335) := by ring
  omega

theorem le_sqrt_half (n : ℕ) : n ≤ Nat.sqrt (querySize n / 2) := by
  have hm : n ≤ powTwoAbove n := by have := (powTwoAbove_bounds n).1; omega
  have sq : n * n ≤ powTwoAbove n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hm hm
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]
  unfold querySize
  generalize powTwoAbove n ^ 2 = b at *
  omega

end B0125
