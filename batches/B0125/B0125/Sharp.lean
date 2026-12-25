module

public import B0125.Bounds

@[expose] public section

namespace B0125

open B0015.Search B0015.Statements B0125.Statements

theorem two_pow_ge {k : ℕ} (hk : 4 ≤ k) : 2 * k + 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

theorem log2_eq {k n : ℕ} (h : n + 3 = 2 ^ k) : Nat.log2 (n + 3) = k := by
  rw [h, Nat.log2_two_pow]

theorem powTwoAbove_two_pow {k n : ℕ} (h : n + 3 = 2 ^ k) : powTwoAbove n = 2 * (n + 3) := by
  unfold powTwoAbove
  rw [log2_eq h, pow_succ, h]
  ring

theorem querySize_two_pow {k n : ℕ} (h : n + 3 = 2 ^ k) :
    querySize n = 8 * (n + 3) ^ 2 + 9 * n + 25 := by
  unfold querySize
  rw [powTwoAbove_two_pow h]
  ring

theorem queryCount_two_pow {k n : ℕ} (hk : 4 ≤ k) (h : n + 3 = 2 ^ k) :
    1 ≤ queryCount n ∧
      8 * n * (n + 3) ^ 2 ≤ queryCount n + 8 * (2 * k + 3) * (n + 3) ^ 2 + n := by
  have big := two_pow_ge hk
  unfold queryCount
  rw [log2_eq h]
  split_ifs with hc
  · omega
  rw [powTwoAbove_two_pow h]
  obtain ⟨t, ht⟩ : ∃ t, n = t + 2 * k + 3 := ⟨n - 2 * k - 3, by omega⟩
  have pos : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [show n - 2 * (k + 1) - 1 = t by omega,
    show 2 * (2 * (n + 3)) ^ 2 = 8 * (n + 3) ^ 2 by ring]
  have e : 8 * n * (n + 3) ^ 2 = 8 * (t * (n + 3) ^ 2) + 8 * (2 * k + 3) * (n + 3) ^ 2 := by
    rw [ht]
    ring
  obtain ⟨v, hv⟩ : ∃ v, 8 * (n + 3) ^ 2 = v + 1 := ⟨8 * (n + 3) ^ 2 - 1, by omega⟩
  have f : 8 * (t * (n + 3) ^ 2) = t * v + t := by
    rw [show 8 * (t * (n + 3) ^ 2) = t * (8 * (n + 3) ^ 2) by ring, hv, Nat.mul_add, Nat.mul_one]
  rw [e, hv, Nat.add_sub_cancel]
  constructor
  · omega
  · omega

theorem varsBelow_single {n : ℕ} (h : 1 ≤ n) : VarsBelow n [[(n - 1, true)]] := by
  intro c hc l hl
  simp only [List.mem_singleton] at hc
  subst hc
  simp only [List.mem_singleton] at hl
  subst hl
  dsimp only
  omega

theorem varCount_single {n : ℕ} (h : 1 ≤ n) : varCount [[(n - 1, true)]] = n := by
  simp only [varCount, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.foldl_cons, List.foldl_nil]
  omega

end B0125
