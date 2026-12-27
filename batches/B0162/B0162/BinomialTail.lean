module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace B0162

open Finset

theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    have hq : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1)) =
        ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = (2 * (2 * m + 1) * m.centralBinom) ^ 2 * (2 * m + 3) := by rw [h]
      _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (m.centralBinom ^ 2 * (2 * m + 1)) := by ring
      _ ≤ 4 * (4 * (m + 1) ^ 2) * 16 ^ m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hq) ih
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

theorem choose_middle_sq_mul_le (N : ℕ) : (N.choose (N / 2)) ^ 2 * N ≤ 4 ^ N := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · have e : 2 * m / 2 = m := by omega
    rw [e, ← Nat.centralBinom_eq_two_mul_choose]
    calc m.centralBinom ^ 2 * (2 * m) ≤ m.centralBinom ^ 2 * (2 * m + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · have e : (2 * m + 1) / 2 = m := by omega
    rw [e]
    have hle : (2 * m + 1).choose m ≤ 2 * m.centralBinom := by
      rcases m with _ | m
      · simp
      · rw [Nat.choose_succ_succ']
        calc (2 * (m + 1)).choose m + (2 * (m + 1)).choose (m + 1) ≤
            (m + 1).centralBinom + (m + 1).centralBinom :=
              Nat.add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)
          _ = 2 * (m + 1).centralBinom := (two_mul _).symm
    calc ((2 * m + 1).choose m) ^ 2 * (2 * m + 1) ≤ (2 * m.centralBinom) ^ 2 * (2 * m + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)
      _ = 4 * (m.centralBinom ^ 2 * (2 * m + 1)) := by ring
      _ ≤ 4 * 16 ^ m := Nat.mul_le_mul_left 4 (centralBinom_sq_mul_le m)
      _ = 4 ^ (2 * m + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

theorem choose_middle_mul_sqrt_le (N : ℕ) :
    (N.choose (N / 2) : ℝ) * Real.sqrt N ≤ 2 ^ N := by
  have h := choose_middle_sq_mul_le N
  have h' : ((N.choose (N / 2) : ℝ) * Real.sqrt N) ^ 2 ≤ ((2 : ℝ) ^ N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← pow_mul, mul_comm N 2, pow_mul]
    norm_num
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h'

theorem two_pow_le_sum_choose (N ρ : ℕ) (h : 2 * ρ + 1 ≤ N) :
    2 ^ N ≤ 2 * ∑ k ∈ range (ρ + 1), N.choose k + (N - 2 * ρ - 1) * N.choose (N / 2) := by
  have h1 : ∑ k ∈ range (N + 1), N.choose k = ∑ k ∈ range (ρ + 1), N.choose k +
      ∑ k ∈ Ico (ρ + 1) (N - ρ), N.choose k + ∑ k ∈ Ico (N - ρ) (N + 1), N.choose k := by
    rw [sum_range_add_sum_Ico _ (by omega : ρ + 1 ≤ N - ρ),
      sum_range_add_sum_Ico _ (by omega : N - ρ ≤ N + 1)]
  have h2 : ∑ k ∈ Ico (N - ρ) (N + 1), N.choose k = ∑ k ∈ range (ρ + 1), N.choose k := by
    rw [sum_Ico_eq_sum_range, show N + 1 - (N - ρ) = ρ + 1 by omega, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show N - ρ + (ρ + 1 - 1 - k) = N - k by omega, Nat.choose_symm (by omega)]
  have h3 : ∑ k ∈ Ico (ρ + 1) (N - ρ), N.choose k ≤ (N - 2 * ρ - 1) * N.choose (N / 2) := by
    calc ∑ k ∈ Ico (ρ + 1) (N - ρ), N.choose k ≤ ∑ k ∈ Ico (ρ + 1) (N - ρ), N.choose (N / 2) :=
          sum_le_sum fun k _ => Nat.choose_le_middle k N
      _ = (N - 2 * ρ - 1) * N.choose (N / 2) := by
          rw [sum_const, smul_eq_mul, Nat.card_Ico]
          congr 1
          omega
  rw [← Nat.sum_range_choose N, h1, h2]
  omega

theorem sum_choose_ge (N t : ℕ) (hN : t + 1 ≤ N) :
    (1 / 2 - (t + 1 : ℝ) / (2 * Real.sqrt N)) * 2 ^ N ≤
      ∑ k ∈ range ((N - t - 1) / 2 + 1), (N.choose k : ℝ) := by
  set ρ := (N - t - 1) / 2
  have hρ : 2 * ρ + 1 ≤ N := by omega
  have hmid : N - 2 * ρ - 1 ≤ t + 1 := by omega
  have h := two_pow_le_sum_choose N ρ hρ
  have h' : 2 ^ N ≤ 2 * ∑ k ∈ range (ρ + 1), N.choose k + (t + 1) * N.choose (N / 2) :=
    h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmid) _)
  have hR : (2 : ℝ) ^ N ≤ 2 * ∑ k ∈ range (ρ + 1), (N.choose k : ℝ) +
      (t + 1) * (N.choose (N / 2) : ℝ) := by
    exact_mod_cast h'
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hc := choose_middle_mul_sqrt_le N
  have key : ((t : ℝ) + 1) * (N.choose (N / 2) : ℝ) ≤ (t + 1) * 2 ^ N / Real.sqrt N := by
    rw [le_div_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have e : (1 / 2 - (t + 1 : ℝ) / (2 * Real.sqrt N)) * 2 ^ N =
      (2 ^ N - (t + 1) * 2 ^ N / Real.sqrt N) / 2 := by
    field_simp
  rw [e]
  linarith

theorem four_mul_sum_choose_ge (N t : ℕ) (hN : t + 1 ≤ N)
    (hsq : 2 * (t + 1 : ℝ) ≤ Real.sqrt N) :
    2 ^ N ≤ 4 * ∑ k ∈ range ((N - t - 1) / 2 + 1), N.choose k := by
  have h := sum_choose_ge N t hN
  have hs : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hsq
  have hfrac : (t + 1 : ℝ) / (2 * Real.sqrt N) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hR : (2 : ℝ) ^ N ≤ 4 * ∑ k ∈ range ((N - t - 1) / 2 + 1), (N.choose k : ℝ) := by
    have : (1 / 4 : ℝ) * 2 ^ N ≤ (1 / 2 - (t + 1 : ℝ) / (2 * Real.sqrt N)) * 2 ^ N :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact_mod_cast hR

end B0162
