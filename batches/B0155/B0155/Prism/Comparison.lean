module

public import B0155.Prism.Upper
public import B0155.Prism.Walks
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

theorem sqrt_thirteen_lt : Real.sqrt 13 < 361 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem exp_nat_gt {n : ℕ} (hn : n ≠ 0) : (2.7182818283 : ℝ) ^ n < Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hn

theorem exp_neg_four_lt : Real.exp (-4) < 1 / 54 := by
  have h := exp_nat_gt (n := 4) (by norm_num)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

theorem exp_neg_seven_lt : Real.exp (-7) < 913 / 1000000 := by
  have h := exp_nat_gt (n := 7) (by norm_num)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

theorem exp_neg_ten_lt : Real.exp (-10) < 1 / 3456 := by
  have h := exp_nat_gt (n := 10) (by norm_num)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

theorem exp_gap_le {t : ℝ} (ht : 7 / 2 ≤ t) :
    Real.exp (-(5 - Real.sqrt 13) * t) ≤ Real.exp (-4) := by
  have h := sqrt_thirteen_lt
  refine Real.exp_le_exp.2 ?_
  nlinarith

theorem exp_gap_split (t : ℝ) : Real.exp (-(7 - Real.sqrt 13) * t) =
    Real.exp (-2 * t) * Real.exp (-(5 - Real.sqrt 13) * t) := by
  rw [← Real.exp_add]
  ring_nf

theorem prism_interchange_ge_large {t : ℝ} (ht : 7 / 2 ≤ t) :
    (1 - 1 / 108) * Real.exp (-2 * t) ≤
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t := by
  have h := prism_interchange_ge (show (0 : ℝ) ≤ t by linarith)
  rw [exp_gap_split] at h
  have h1 := exp_gap_le ht
  have h2 := exp_neg_four_lt
  have hu := Real.exp_pos (-2 * t)
  nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

theorem prism_walks_le_large (k : ℕ) (hk : k = 5 ∨ k = 6) {t : ℝ} (ht : 7 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates k prismRates)) t ≤
      (15 / 16 + 524 / 10000) * Real.exp (-2 * t) := by
  refine prism_walks_distance_le_small k hk ?_
  refine (Real.exp_le_exp.2 (by linarith : -2 * t ≤ -7)).trans exp_neg_seven_lt.le

theorem prism_walks_lt_interchange (k : ℕ) (hk : k = 5 ∨ k = 6) {t : ℝ} (ht : 7 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates k prismRates)) t <
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t := by
  have h1 := prism_walks_le_large k hk ht
  have h2 := prism_interchange_ge_large ht
  have hu := Real.exp_pos (-2 * t)
  nlinarith

theorem prism_interchange_le_fifteen {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 6 prismRates)) t ≤ 15 * Real.exp (-2 * t) := by
  have h := prism_interchange_le ht
  have h2 : Real.exp (-5 / 2 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.2 (by linarith)
  linarith

theorem prism_interchange_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ worstCaseDistance (generator (interchangeRates 6 prismRates)) t ≤ ε := by
  obtain ⟨t, ht, hle⟩ := exists_exp_neg_mul_le (show 0 < ε / 15 by positivity)
    (show (0 : ℝ) < 2 by norm_num)
  refine ⟨t, ht, (prism_interchange_le_fifteen ht).trans ?_⟩
  have := hle t le_rfl
  linarith

theorem prism_mixingTime_lt (k : ℕ) (hk : k = 5 ∨ k = 6) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 99 / 100 * Real.exp (-7)) :
    mixingTime (generator (independentWalksRates k prismRates)) ε <
      mixingTime (generator (interchangeRates 6 prismRates)) ε := by
  refine mixingTime_lt_mixingTime (isReversibleRates_interchange_unitRates 6 triangularPrism)
    (T₀ := 7 / 2) (by norm_num) hε (fun t ht => prism_walks_lt_interchange k hk ht) ?_
    (prism_interchange_eventually hε)
  have h := prism_interchange_ge_large (show (7 : ℝ) / 2 ≤ 7 / 2 from le_rfl)
  rw [show -2 * (7 / 2 : ℝ) = -7 by norm_num] at h
  have he := Real.exp_pos (-7)
  linarith

theorem prism_counterexample : Statements.PrismCounterexample := by
  have hd5 : ∀ t, worstCaseDistance (generator (interchangeRates 5 prismRates)) t =
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t :=
    worstCaseDistance_interchange_restrictLast 5 prismRates
  have hm5 : ∀ ε, mixingTime (generator (interchangeRates 5 prismRates)) ε =
      mixingTime (generator (interchangeRates 6 prismRates)) ε :=
    mixingTime_interchange_restrictLast 5 prismRates
  refine ⟨?_, ?_, fun t ht => prism_walks_lt_interchange 6 (Or.inr rfl) ht,
    fun ε hε hε' => prism_mixingTime_lt 6 (Or.inr rfl) hε hε', fun t ht => ⟨?_, ?_, ?_⟩,
    fun t ht => ⟨hd5 t, prism_walks_distance_le 5 (Or.inl rfl) ht⟩, fun t ht => ?_,
    fun ε hε hε' => ?_⟩
  · have h := (abs_le.1 (prism_walks_distance_le 6 (Or.inr rfl) (show (0 : ℝ) ≤ 10 by norm_num))).2
    have e : Real.exp (-3 * 10) = Real.exp (-20) * Real.exp (-10) := by
      rw [← Real.exp_add]
      norm_num
    rw [e, show -2 * (10 : ℝ) = -20 by norm_num] at h
    have h1 := exp_neg_ten_lt
    have h2 := Real.exp_pos (-20)
    nlinarith
  · have h := prism_interchange_ge (show (0 : ℝ) ≤ 10 by norm_num)
    rw [exp_gap_split, show -2 * (10 : ℝ) = -20 by norm_num] at h
    have h1 := exp_gap_le (show (7 : ℝ) / 2 ≤ 10 by norm_num)
    have h2 := exp_neg_four_lt
    have h3 := Real.exp_pos (-20)
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
  · exact prism_walks_distance_le 6 (Or.inr rfl) ht
  · have h := prism_interchange_ge ht
    have h1 := Real.exp_pos (-(7 - Real.sqrt 13) * t)
    nlinarith
  · exact prism_interchange_le ht
  · rw [hd5]
    exact prism_walks_lt_interchange 5 (Or.inl rfl) ht
  · rw [hm5]
    exact prism_mixingTime_lt 5 (Or.inl rfl) hε hε'

end

end B0155
