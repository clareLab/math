module

public import B0155.Small.CycleFour

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

theorem exp_neg_two_mul_le_inv {t c : ℝ} (hc : 0 < c) (ht : Real.log c / 2 ≤ t) :
    Real.exp (-2 * t) ≤ 1 / c := by
  have h : Real.exp (-2 * t) ≤ Real.exp (-Real.log c) := Real.exp_le_exp.2 (by linarith)
  rwa [Real.exp_neg, Real.exp_log hc, ← one_div] at h

theorem exp_neg_two_mul_half_log {v : ℝ} (hv : 0 < v) :
    Real.exp (-2 * (-Real.log v / 2)) = v := by
  rw [show -2 * (-Real.log v / 2) = Real.log v by ring, Real.exp_log hv]

theorem half_log_le_neg_half_log {v c : ℝ} (hv : 0 < v) (hvc : v ≤ 1 / c) :
    Real.log c / 2 ≤ -Real.log v / 2 := by
  have h : Real.log v ≤ Real.log (1 / c) := Real.log_le_log hv hvc
  rw [one_div, Real.log_inv] at h
  linarith

def cycleFourInterchangeValue (u : ℝ) : ℝ := 7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24

def cycleFourWalkValue (u : ℝ) : ℝ :=
  (280 * u + 140 * u ^ 2 - 280 * u ^ 3 - 210 * u ^ 4 + 168 * u ^ 5 + 140 * u ^ 6
    - 40 * u ^ 7 - 35 * u ^ 8) / 256

def cycleFourThreeWalkValue (u : ℝ) : ℝ :=
  (60 * u + 30 * u ^ 2 - 40 * u ^ 3 - 30 * u ^ 4 + 12 * u ^ 5 + 10 * u ^ 6) / 64

theorem cycleFour_interchange_closed {t : ℝ} (ht : Real.log 3 / 2 ≤ t) :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t =
      cycleFourInterchangeValue (Real.exp (-2 * t)) := by
  rw [cycleFour_interchange_distance, cycleFour_interchange_formula (Real.exp_pos _)
    (exp_neg_two_mul_le_inv (by norm_num) ht)]
  rfl

theorem cycleFour_walk_closed {t : ℝ} (ht : Real.log 3 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t =
      cycleFourWalkValue (Real.exp (-2 * t)) := by
  rw [cycleFour_walk_distance]
  exact cycleFour_walk_formula_four (Real.exp_pos _) (exp_neg_two_mul_le_inv (by norm_num) ht)

theorem cycleFour_three_walk_closed {t : ℝ} (ht : Real.log 3 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t =
      cycleFourThreeWalkValue (Real.exp (-2 * t)) := by
  rw [cycleFour_walk_distance]
  exact cycleFour_walk_formula_three (Real.exp_pos _) (exp_neg_two_mul_le_inv (by norm_num) ht)

theorem cycleFour_three_interchange (t : ℝ) :
    worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t =
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t :=
  worstCaseDistance_interchange_restrictLast 3 cycleFourRates t

theorem cycleFourWalkValue_lt {u : ℝ} (hu : 0 < u) (hu10 : u ≤ 1 / 10) :
    cycleFourWalkValue u < cycleFourInterchangeValue u := by
  unfold cycleFourWalkValue cycleFourInterchangeValue
  have key : 768 * (7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 -
      (280 * u + 140 * u ^ 2 - 280 * u ^ 3 - 210 * u ^ 4 + 168 * u ^ 5 + 140 * u ^ 6
        - 40 * u ^ 7 - 35 * u ^ 8) / 256) =
      u * (56 - 612 * u + 712 * u ^ 2 + 598 * u ^ 3 - 504 * u ^ 4 - 420 * u ^ 5 +
        120 * u ^ 6 + 105 * u ^ 7) := by ring
  have h1 : 0 ≤ (1 / 10 - u) * (3 / 4 - u) := mul_nonneg (by linarith) (by linarith)
  have h4 : u ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ hu.le hu10 4
  have h5 : u ^ 5 ≤ (1 / 10) ^ 5 := pow_le_pow_left₀ hu.le hu10 5
  have hb : 0 < 56 - 612 * u + 712 * u ^ 2 + 598 * u ^ 3 - 504 * u ^ 4 - 420 * u ^ 5 +
      120 * u ^ 6 + 105 * u ^ 7 := by
    nlinarith [pow_pos hu 3, pow_pos hu 6, pow_pos hu 7]
  nlinarith [mul_pos hu hb]

theorem cycleFourThreeWalkValue_lt {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    cycleFourThreeWalkValue u < cycleFourInterchangeValue u := by
  unfold cycleFourThreeWalkValue cycleFourInterchangeValue
  have key : 7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 -
      (60 * u + 30 * u ^ 2 - 40 * u ^ 3 - 30 * u ^ 4 + 12 * u ^ 5 + 10 * u ^ 6) / 64 =
      u * (11 / 48 - 23 / 32 * u + 11 / 24 * u ^ 2 + 41 / 96 * u ^ 3 - 3 / 16 * u ^ 4 -
        5 / 32 * u ^ 5) := by ring
  have h1 : 0 ≤ (1 / 3 - u) * (163 / 132 - u) := mul_nonneg (by linarith) (by linarith)
  have h4 : u ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ hu.le hu3 4
  have h5 : u ^ 5 ≤ (1 / 3) ^ 5 := pow_le_pow_left₀ hu.le hu3 5
  have hb : 0 < 11 / 48 - 23 / 32 * u + 11 / 24 * u ^ 2 + 41 / 96 * u ^ 3 - 3 / 16 * u ^ 4 -
      5 / 32 * u ^ 5 := by
    nlinarith [pow_pos hu 3]
  nlinarith [mul_pos hu hb]

theorem cycleFourInterchangeValue_le {u : ℝ} (hu : 0 ≤ u) :
    cycleFourInterchangeValue u ≤ 7 / 6 * u := by
  unfold cycleFourInterchangeValue
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4]

theorem cycleFour_interchange_small {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t ≤ ε := by
  set v := min (1 / 3) (6 * ε / 7)
  have hv : 0 < v := lt_min (by norm_num) (by positivity)
  have hv3 : v ≤ 1 / 3 := min_le_left _ _
  have ht3 := half_log_le_neg_half_log hv hv3
  refine ⟨-Real.log v / 2, le_trans (by positivity) ht3, ?_⟩
  rw [cycleFour_interchange_closed ht3, exp_neg_two_mul_half_log hv]
  have := cycleFourInterchangeValue_le hv.le
  have hv' : v ≤ 6 * ε / 7 := min_le_right _ _
  linarith

theorem exp_neg_two_mul_half_log_eq {c : ℝ} (hc : 0 < c) :
    Real.exp (-2 * (Real.log c / 2)) = 1 / c := by
  rw [show -2 * (Real.log c / 2) = -Real.log c by ring, Real.exp_neg, Real.exp_log hc, one_div]

theorem half_log_three_le_half_log_ten : Real.log 3 / 2 ≤ Real.log 10 / 2 := by
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 10)
  linarith

theorem cycleFour_interchange_at_log_ten :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) (Real.log 10 / 2) =
      27359 / 240000 := by
  rw [cycleFour_interchange_closed half_log_three_le_half_log_ten,
    exp_neg_two_mul_half_log_eq (by norm_num)]
  unfold cycleFourInterchangeValue
  norm_num

theorem cycleFour_interchange_at_log_three :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) (Real.log 3 / 2) =
      689 / 1944 := by
  rw [cycleFour_interchange_closed le_rfl, exp_neg_two_mul_half_log_eq (by norm_num)]
  unfold cycleFourInterchangeValue
  norm_num

theorem cycleFour_walk_lt {t : ℝ} (ht : Real.log 10 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t := by
  have ht3 := half_log_three_le_half_log_ten.trans ht
  rw [cycleFour_walk_closed ht3, cycleFour_interchange_closed ht3]
  exact cycleFourWalkValue_lt (Real.exp_pos _) (exp_neg_two_mul_le_inv (by norm_num) ht)

theorem cycleFour_three_walk_lt {t : ℝ} (ht : Real.log 3 / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t := by
  rw [cycleFour_three_walk_closed ht, cycleFour_three_interchange, cycleFour_interchange_closed ht]
  exact cycleFourThreeWalkValue_lt (Real.exp_pos _) (exp_neg_two_mul_le_inv (by norm_num) ht)

theorem half_log_nonneg {c : ℝ} (hc : 1 ≤ c) : 0 ≤ Real.log c / 2 :=
  div_nonneg (Real.log_nonneg hc) (by norm_num)

theorem cycleFour_mixingTime_lt {ε : ℝ} (hε : 0 < ε) (hε9 : ε < 27359 / 240000) :
    mixingTime (generator (independentWalksRates 4 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 4 cycleFourRates)) ε := by
  refine mixingTime_lt_mixingTime (isReversibleRates_interchange_unitRates 4 _)
    (half_log_nonneg (by norm_num)) hε (fun t ht => cycleFour_walk_lt ht) ?_
    (cycleFour_interchange_small hε)
  rw [cycleFour_interchange_at_log_ten]
  linarith

theorem cycleFour_three_mixingTime_lt {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 689 / 1944) :
    mixingTime (generator (independentWalksRates 3 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 3 cycleFourRates)) ε := by
  refine mixingTime_lt_mixingTime (isReversibleRates_interchange_unitRates 3 _)
    (half_log_nonneg (by norm_num)) hε (fun t ht => cycleFour_three_walk_lt ht) ?_ ?_
  · rw [cycleFour_three_interchange, cycleFour_interchange_at_log_three]
    linarith
  · obtain ⟨t, ht0, ht⟩ := cycleFour_interchange_small hε
    exact ⟨t, ht0, (cycleFour_three_interchange t).trans_le ht⟩

def CycleFourComparison : Prop :=
  let w := unitRates (SimpleGraph.cycleGraph 4)
  let dIP := worstCaseDistance (generator (interchangeRates 4 w))
  let dRW := worstCaseDistance (generator (independentWalksRates 4 w))
  let dIP3 := worstCaseDistance (generator (interchangeRates 3 w))
  let dRW3 := worstCaseDistance (generator (independentWalksRates 3 w))
  (∀ t : ℝ, Real.log 3 / 2 ≤ t →
    dIP t = 7 / 6 * Real.exp (-2 * t) - Real.exp (-2 * t) ^ 2 / 4 - Real.exp (-2 * t) ^ 3 / 6
      - Real.exp (-2 * t) ^ 4 / 24 ∧
    dRW t = (280 * Real.exp (-2 * t) + 140 * Real.exp (-2 * t) ^ 2 - 280 * Real.exp (-2 * t) ^ 3
      - 210 * Real.exp (-2 * t) ^ 4 + 168 * Real.exp (-2 * t) ^ 5 + 140 * Real.exp (-2 * t) ^ 6
      - 40 * Real.exp (-2 * t) ^ 7 - 35 * Real.exp (-2 * t) ^ 8) / 256) ∧
  (∀ t : ℝ, Real.log 10 / 2 ≤ t → dRW t < dIP t) ∧
  (∀ ε : ℝ, 0 < ε → ε < 27359 / 240000 →
    mixingTime (generator (independentWalksRates 4 w)) ε <
      mixingTime (generator (interchangeRates 4 w)) ε) ∧
  (∀ t : ℝ, Real.log 3 / 2 ≤ t →
    dIP3 t = dIP t ∧
    dRW3 t = (60 * Real.exp (-2 * t) + 30 * Real.exp (-2 * t) ^ 2 - 40 * Real.exp (-2 * t) ^ 3
      - 30 * Real.exp (-2 * t) ^ 4 + 12 * Real.exp (-2 * t) ^ 5 + 10 * Real.exp (-2 * t) ^ 6) / 64 ∧
    dRW3 t < dIP3 t) ∧
  ∀ ε : ℝ, 0 < ε → ε < 689 / 1944 →
    mixingTime (generator (independentWalksRates 3 w)) ε <
      mixingTime (generator (interchangeRates 3 w)) ε

theorem cycle_four_counterexample : CycleFourComparison := by
  simp only [CycleFourComparison]
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun t ht => cycleFour_walk_lt ht,
    fun ε hε hε9 => cycleFour_mixingTime_lt hε hε9, fun t ht => ⟨cycleFour_three_interchange t,
      ?_, cycleFour_three_walk_lt ht⟩, fun ε hε hε3 => cycleFour_three_mixingTime_lt hε hε3⟩
  · rw [cycleFour_interchange_closed ht]
    rfl
  · rw [cycleFour_walk_closed ht]
    rfl
  · rw [cycleFour_three_walk_closed ht]
    rfl

end

end B0155
