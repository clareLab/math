module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0206.Optimal

open Real Finset

noncomputable def strictLowerSum (n : ℕ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, if l < k then (((k : ℕ) : ℝ) - (l : ℕ))⁻¹ else 0

theorem sum_range_sub_inv (k : ℕ) :
    ∑ l ∈ range k, ((k : ℝ) - l)⁻¹ = harmonic k := by
  rw [harmonic]
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring_nf

theorem strictLowerSum_eq (n : ℕ) :
    strictLowerSum n = ∑ k ∈ range n, (harmonic k : ℝ) := by
  rw [strictLowerSum]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l : Fin n,
    if (l : ℕ) < k then ((k : ℝ) - (l : ℕ))⁻¹ else 0) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < k then ((k : ℝ) - l)⁻¹ else 0) n,
    ← Finset.sum_filter, ← sum_range_sub_inv]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  have := Finset.mem_range.1 hk
  omega

theorem mul_log_sub_one_le_strictLowerSum (n : ℕ) :
    n * (log n - 1) ≤ strictLowerSum n := by
  rw [strictLowerSum_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hH := log_add_one_le_harmonic n
    have hstep : (n : ℝ) * (log (n + 1) - log n) ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hn')
      rw [log_div (by positivity) hn'.ne'] at h
      have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      rw [h2] at h
      calc (n : ℝ) * (log (n + 1) - log n) ≤ n * (1 / n) :=
            mul_le_mul_of_nonneg_left h hn'.le
        _ = 1 := by field_simp
    push_cast at hH ⊢
    nlinarith

theorem log_succ_div_five_le (n : ℕ) (hn : 1 ≤ n) :
    log (n + 1) / 5 ≤ max 1 ((log n - 1) / π) := by
  have hl2 := log_two_gt_d9
  have hu2 := log_two_lt_d9
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    norm_num
  rcases Nat.lt_or_ge n 64 with hlt | hge
  · refine le_max_of_le_left ?_
    have h : log (n + 1) ≤ log 64 := by
      apply log_le_log (by positivity)
      have : (n : ℝ) ≤ 63 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
      linarith
    linarith
  · refine le_max_of_le_right ?_
    have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hge
    have hnpos : (0 : ℝ) < n := by linarith
    have hL : log 64 ≤ log n := log_le_log (by norm_num) hn'
    have hstep : log (n + 1) ≤ log n + 1 / 64 := by
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hnpos)
      rw [log_div (by positivity) hnpos.ne'] at h
      have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      rw [h2] at h
      have h3 : 1 / (n : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hn'
      linarith
    have hpos : 0 ≤ log (n + 1) := log_nonneg (by linarith)
    have hπ := pi_lt_d4
    have hπ0 := pi_pos
    rw [div_le_div_iff₀ (by norm_num) hπ0]
    nlinarith [mul_le_mul_of_nonneg_right hπ.le hpos]

end B0206.Optimal
