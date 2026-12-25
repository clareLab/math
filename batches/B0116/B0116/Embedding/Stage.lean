module

public import B0116.Information.TruncatedLaw
public import B0116.Metric.SimpleMaps
public import B0039.Comparison.Main

@[expose] public section

namespace B0116

open MeasureTheory Finset Real Filter Topology

noncomputable section

def wordCount (n : ℕ) : ℕ := (n + 1) ^ 4

theorem wordCount_pos (n : ℕ) : 0 < wordCount n := by
  unfold wordCount
  positivity

def stageError (n : ℕ) : ℝ :=
  (1 + (Fintype.card (Fin (n + 1)) * Fintype.card (Fin (n + 1)) : ℕ) *
    Real.logb 2 (wordCount n + 1)) / wordCount n

theorem stageError_nonneg (n : ℕ) : 0 ≤ stageError n := by
  unfold stageError
  have h : 0 ≤ Real.logb 2 ((wordCount n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg (wordCount n) : (0 : ℝ) ≤ _)])
  positivity

theorem stageError_le (n : ℕ) : stageError n ≤ 6 * (1 / ((n : ℝ) + 1)) := by
  have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set m : ℝ := (n : ℝ) + 1 with hmdef
  have hW : ((wordCount n : ℕ) : ℝ) = m ^ 4 := by
    unfold wordCount
    push_cast
    rfl
  have hcard : ((Fintype.card (Fin (n + 1)) * Fintype.card (Fin (n + 1)) : ℕ) : ℝ) = m ^ 2 := by
    rw [Fintype.card_fin]
    push_cast
    ring
  have hlog1 : Real.logb 2 m ≤ m := by
    have h := B0039.logb_nat_le (n + 1)
    push_cast at h
    exact h
  have hm4 : 1 ≤ m ^ 4 := one_le_pow₀ hm
  have hlog : Real.logb 2 (m ^ 4 + 1) ≤ 1 + 4 * m := by
    have h1 : Real.logb 2 (m ^ 4 + 1) ≤ Real.logb 2 (2 * m ^ 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow] at h1
    push_cast at h1
    linarith
  unfold stageError
  rw [hW, hcard]
  have hm0 : 0 < m := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : 6 * (1 / m) * m ^ 4 = 6 * m ^ 3 := by
    field_simp
  rw [e]
  have h2 : m ^ 2 * Real.logb 2 (m ^ 4 + 1) ≤ m ^ 2 * (1 + 4 * m) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith [pow_le_pow_right₀ hm (show 2 ≤ 3 by norm_num), one_le_pow₀ (n := 3) hm]

theorem tendsto_stageError : Tendsto stageError atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h stageError_nonneg
    stageError_le

theorem tendsto_wordCount : Tendsto (fun n => (wordCount n : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_id)
  unfold wordCount
  exact (Nat.le_succ n).trans (Nat.le_self_pow (by norm_num) _)

section Values

variable (Y : ℕ → B0039.HadamardSpace) (g : ∀ n, (Fin (wordCount n) → Fin (n + 1)) → Y n)

def stageValue (n : ℕ) (w : Fin (n + 1) × Fin (n + 1) → ℝ) : ℝ :=
  ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
    (∏ i, w (z i)) * dist (g n fun i => (z i).1) (g n fun i => (z i).2) ^ 2

def expectedBits (n : ℕ) (w : Fin (n + 1) × Fin (n + 1) → ℝ) : ℝ :=
  ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1), (∏ i, w (z i)) * wordEntropyBits z

variable {K : ℝ} (hg : ∀ n x y, K⁻¹ * (typeEntropyBits x y / wordCount n) - stageError n ≤
  dist (g n x) (g n y) ^ 2 ∧ dist (g n x) (g n y) ^ 2 ≤
    typeEntropyBits x y / wordCount n + stageError n)

include hg

theorem stageValue_le (n : ℕ) {w : Fin (n + 1) × Fin (n + 1) → ℝ} (hw0 : ∀ r, 0 ≤ w r)
    (hw1 : ∑ r, w r = 1) : stageValue Y g n w ≤ expectedBits n w + stageError n := by
  have hW1 := sum_weight (N := wordCount n) w hw1
  unfold stageValue expectedBits
  calc ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
        (∏ i, w (z i)) * dist (g n fun i => (z i).1) (g n fun i => (z i).2) ^ 2
      ≤ ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
          (∏ i, w (z i)) * (wordEntropyBits z + stageError n) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((hg n _ _).2)
          (prod_nonneg fun i _ => hw0 _)
    _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hW1, one_mul]

theorem le_stageValue (n : ℕ) {w : Fin (n + 1) × Fin (n + 1) → ℝ} (hw0 : ∀ r, 0 ≤ w r)
    (hw1 : ∑ r, w r = 1) : K⁻¹ * expectedBits n w - stageError n ≤ stageValue Y g n w := by
  have hW1 := sum_weight (N := wordCount n) w hw1
  unfold stageValue expectedBits
  calc K⁻¹ * ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
        (∏ i, w (z i)) * wordEntropyBits z - stageError n
      = ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
          (∏ i, w (z i)) * (K⁻¹ * wordEntropyBits z - stageError n) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hW1, one_mul, mul_sum]
        refine congrArg (· - stageError n) (sum_congr rfl fun z _ => ?_)
        ring
    _ ≤ ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
          (∏ i, w (z i)) * dist (g n fun i => (z i).1) (g n fun i => (z i).2) ^ 2 :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((hg n _ _).1)
          (prod_nonneg fun i _ => hw0 _)

end Values

theorem tendsto_expectedBits {c : ℕ} {n0 : ℕ} {L : ℝ}
    (w : ∀ n, Fin (n + 1) × Fin (n + 1) → ℝ) (hw0 : ∀ n r, 0 ≤ w n r)
    (hw1 : ∀ n, ∑ r, w n r = 1) (S : ∀ n, Finset (Fin (n + 1) × Fin (n + 1)))
    (hcard : ∀ n, #(S n) ≤ c) (hS : ∀ n, ∀ r ∉ S n, w n r = 0)
    (hL : ∀ n, n0 ≤ n → lawEntropyBits (w n) = L) :
    Tendsto (fun n => expectedBits n (w n)) atTop (𝓝 L) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε : ℝ := η * Real.log 2 / (8 * (c + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := exists_sum_weight_negMulLog_freq_le hε
  set M' := max M 0 with hM'def
  have hM' : ∀ (R : Type) [Fintype R] [DecidableEq R] (w : R → ℝ), (∀ a, 0 ≤ w a) →
      ∑ a, w a = 1 → ∀ (P : R → Prop) [DecidablePred P] (N : ℕ), 0 < N →
      ∑ z : Fin N → R, (∏ i, w (z i)) *
          |negMulLog (freq P z) - negMulLog (∑ a, w a * if P a then 1 else 0)| ≤
        ε + M' / N := by
    intro R _ _ w hw0 hw1 P _ N hN
    refine (hM R w hw0 hw1 P N hN).trans ?_
    have : M / (N : ℝ) ≤ M' / N :=
      div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)
    linarith
  have hlarge : ∀ᶠ n in atTop, M' / (wordCount n : ℝ) ≤ ε := by
    have h := (tendsto_wordCount.const_div_atTop M').eventually (gt_mem_nhds hε)
    filter_upwards [h] with n hn
    exact hn.le
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hlarge
  refine ⟨max N0 n0, fun n hn => ?_⟩
  have hn0 : n0 ≤ n := (le_max_right _ _).trans hn
  have hnN : N0 ≤ n := (le_max_left _ _).trans hn
  have hbound := sum_weight_abs_wordEntropyBits_le hε (le_max_right M 0) hM' (wordCount_pos n)
    (w n) (hw0 n) (hw1 n) (S n) (hS n)
  rw [hL n hn0] at hbound
  have hW1 := sum_weight (N := wordCount n) (w n) (hw1 n)
  have habs : |expectedBits n (w n) - L| ≤
      ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
        (∏ i, w n (z i)) * |wordEntropyBits z - L| := by
    unfold expectedBits
    have e : ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
          (∏ i, w n (z i)) * wordEntropyBits z - L =
        ∑ z : Fin (wordCount n) → Fin (n + 1) × Fin (n + 1),
          (∏ i, w n (z i)) * (wordEntropyBits z - L) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hW1, one_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => hw0 n _)]
  have hc : ((#(S n) : ℕ) : ℝ) ≤ c := by exact_mod_cast hcard n
  have hsmall := hN0 n hnN
  rw [Real.dist_eq]
  calc |expectedBits n (w n) - L| ≤ 4 * #(S n) * (ε + M' / wordCount n) / Real.log 2 :=
        habs.trans hbound
    _ ≤ 4 * c * (2 * ε) / Real.log 2 := by
        refine div_le_div_of_nonneg_right ?_ hl.le
        have h0 : 0 ≤ ε + M' / wordCount n := by
          have : 0 ≤ M' / (wordCount n : ℝ) := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
          linarith
        have h1 : ε + M' / wordCount n ≤ 2 * ε := by linarith
        have h2 : (4 : ℝ) * #(S n) ≤ 4 * c := by linarith
        calc 4 * (#(S n) : ℝ) * (ε + M' / wordCount n) ≤ 4 * c * (ε + M' / wordCount n) :=
              mul_le_mul_of_nonneg_right h2 h0
          _ ≤ 4 * c * (2 * ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < η := by
        rw [hεdef]
        have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        rw [div_lt_iff₀ hl]
        field_simp
        nlinarith

end

end B0116
