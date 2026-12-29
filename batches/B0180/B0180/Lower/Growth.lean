module

public import B0180.Lower.Listing
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Filter B0180.Statements

theorem exists_factorial_parameters (η : ℝ) (hη : 0 < η) :
    ∃ q u : ℕ, u ≤ q ∧ 2 ^ q ≤ u.factorial ∧ (2 : ℝ) ^ q / u.factorial ≤ η ∧
      (u : ℝ) / q ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / η)
  have hNη : 1 / ((N + 1 : ℕ) : ℝ) ≤ η := by
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : 1 / η < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hη] at h1
    linarith
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop ((2 : ℝ) ^ (N + 1))
  obtain ⟨U, hU⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 _ (lt_min hη one_pos))
  have hu1 : 1 ≤ max U 1 := le_max_right _ _
  have hUu := hU (max U 1) (le_max_left _ _)
  have h2 : (2 : ℝ) ^ ((N + 1) * max U 1) = ((2 : ℝ) ^ (N + 1)) ^ max U 1 := by rw [pow_mul]
  have hfac : (0 : ℝ) < (max U 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨(N + 1) * max U 1, max U 1, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  · have h3 : (2 : ℝ) ^ ((N + 1) * max U 1) < (max U 1).factorial := by
      rw [h2]
      have h4 := lt_of_lt_of_le hUu (min_le_right _ _)
      rwa [div_lt_one hfac] at h4
    exact_mod_cast h3.le
  · rw [h2]
    exact hUu.le.trans (min_le_left _ _)
  · have hu : (0 : ℝ) < (max U 1 : ℕ) := by exact_mod_cast hu1
    calc ((max U 1 : ℕ) : ℝ) / (((N + 1) * max U 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          field_simp
      _ ≤ η := hNη

theorem lower_bound_growth (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d C : ℕ, d₀ ≤ d → ValidConstant d C → ((1 - ε) * d) ^ d ≤ C := by
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨q, u, huq, hqu, hqη, huη⟩ := exists_factorial_parameters (ε / 4) hη
  have hε1 : 0 < 1 - ε := by linarith
  have hϱ : 1 < (1 - 3 * (ε / 4)) / (1 - ε) := by
    rw [lt_div_iff₀ hε1]
    linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hϱ
  obtain ⟨D1, hD1⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 1 one_pos)
  obtain ⟨D2, hD2⟩ := exists_nat_ge ((q.factorial : ℝ) / (ε / 4))
  refine ⟨max (max D1 2) D2, le_max_of_le_left (le_max_right _ _), ?_⟩
  intro d C hd hC
  have hdD1 : D1 ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hd)
  have hdD2 : (D2 : ℝ) ≤ d := by exact_mod_cast le_trans (le_max_right _ _) hd
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdq : (q.factorial : ℝ) ≤ ε / 4 * d := by
    have := hD2.trans hdD2
    rw [div_le_iff₀ hη] at this
    linarith
  have hqd : q.factorial ≤ d := by
    have : (q.factorial : ℝ) ≤ d := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε / 4) hdR]
    exact_mod_cast this
  have hb := (lower_bound_listing d q u C huq hqd hqu hC).1
  have hA : (1 - ε / 4) * d ≤ (d : ℝ) - q.factorial := by linarith
  have hB : 1 - ε / 4 ≤ 1 - (2 : ℝ) ^ q / u.factorial := by linarith
  have hCc : 1 - ε / 4 ≤ 1 - (u : ℝ) / q := by linarith
  have h1η : 0 ≤ 1 - ε / 4 := by linarith
  have hdq0 : (0 : ℝ) ≤ (d : ℝ) - q.factorial := sub_nonneg.mpr (by exact_mod_cast hqd)
  have hB0 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ q / u.factorial := by linarith
  have bern : 1 - 3 * (ε / 4) ≤ (1 - ε / 4) ^ 3 := by nlinarith [sq_nonneg (ε / 4)]
  have hbase : (1 - 3 * (ε / 4)) * d ≤
      ((d : ℝ) - q.factorial) * (1 - 2 ^ q / u.factorial) * (1 - u / q) := by
    calc (1 - 3 * (ε / 4)) * d ≤ (1 - ε / 4) ^ 3 * d := mul_le_mul_of_nonneg_right bern hdR
      _ = ((1 - ε / 4) * d) * (1 - ε / 4) * (1 - ε / 4) := by ring
      _ ≤ ((d : ℝ) - q.factorial) * (1 - ε / 4) * (1 - ε / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA h1η) h1η
      _ ≤ ((d : ℝ) - q.factorial) * (1 - 2 ^ q / u.factorial) * (1 - ε / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hdq0) h1η
      _ ≤ ((d : ℝ) - q.factorial) * (1 - 2 ^ q / u.factorial) * (1 - u / q) :=
          mul_le_mul_of_nonneg_left hCc (mul_nonneg hdq0 hB0)
  have h3 : (0 : ℝ) ≤ (1 - 3 * (ε / 4)) * d := mul_nonneg (by linarith) hdR
  have hpow : ((1 - 3 * (ε / 4)) * d) ^ d ≤ C * d.choose 2 :=
    (pow_le_pow_left₀ h3 hbase d).trans hb
  have hϱpos : (0 : ℝ) < ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d := pow_pos (by linarith) d
  have hch : (d.choose 2 : ℝ) ≤ ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d := by
    have h4 := hD1 d hdD1
    rw [div_lt_one hϱpos] at h4
    have h5 : d.choose 2 ≤ d ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h6 : (d.choose 2 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast h5
    linarith
  have heq : (1 - 3 * (ε / 4)) * d = (1 - 3 * (ε / 4)) / (1 - ε) * ((1 - ε) * d) := by
    field_simp
  rw [heq, mul_pow] at hpow
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h7 : ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d * ((1 - ε) * d) ^ d ≤
      ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d * C := by
    calc ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d * ((1 - ε) * d) ^ d ≤ C * d.choose 2 := hpow
      _ ≤ C * ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d := mul_le_mul_of_nonneg_left hch hC0
      _ = ((1 - 3 * (ε / 4)) / (1 - ε)) ^ d * C := mul_comm _ _
  exact le_of_mul_le_mul_left h7 hϱpos

end B0180
