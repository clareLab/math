module

public import B0111.EulerProduct

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset

theorem central_constant_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ^ 2 ≤ 1 / 2) :
    8 / 3 * ρ / (1 - ρ) ^ 2 + 16 * ρ / (1 - ρ) ≤ 61 := by
  have hρ : ρ ≤ 0.7072 := by nlinarith
  have hd : 0 < 1 - ρ := by linarith
  have hd2 : 0 < (1 - ρ) ^ 2 := by positivity
  have e : 8 / 3 * ρ / (1 - ρ) ^ 2 + 16 * ρ / (1 - ρ) = (8 / 3 * ρ + 16 * ρ * (1 - ρ)) /
      (1 - ρ) ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ hd2]
  nlinarith [sq_nonneg (ρ - 0.7072)]

variable {ι : Type*} [DecidableEq ι] {deg : ι → ℕ} {places : ℕ → Finset ι}
  (hmem : ∀ v d, v ∈ places d ↔ deg v = d) (hpos : ∀ v, 0 < deg v)
  {pair : ι → ℂ × ℂ} (h1 : ∀ v, ‖(pair v).1‖ = 1) (h2 : ∀ v, ‖(pair v).2‖ = 1)

include hmem hpos h1 h2 in
theorem norm_sum_central_tail_le {q : ℕ} (hq : 2 ≤ q)
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hqρ : (q : ℝ) * ρ ^ 2 = 1) {N : ℕ} :
    ‖∑ v ∈ placesUpTo places N, (logLocalFactor (pair v) ((ρ : ℂ) ^ deg v) -
        ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * ((ρ : ℂ) ^ deg v) ^ k / k)‖ ≤
      61 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hρ2 : ρ ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have hd : 0 < 1 - ρ := by linarith
  have hnu : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  set t : ι → ℂ := fun v => logLocalFactor (pair v) ((ρ : ℂ) ^ deg v) -
    ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * ((ρ : ℂ) ^ deg v) ^ k / k with ht
  have hqd : ∀ d : ℕ, (q : ℝ) ^ d * ρ ^ (2 * d) = 1 := fun d => by
    rw [pow_mul, ← mul_pow, hqρ, one_pow]
  have hA : ∀ d, N < 2 * d → d ≤ N →
      ∑ v ∈ places d, ‖t v‖ ≤ 8 / 3 * ρ ^ d / (1 - ρ) := by
    intro d hd2 hdN
    have hd0 : 0 < d := by omega
    have hdiv : N / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hv : ∀ v ∈ places d, ‖t v‖ ≤ 4 / 3 * ρ ^ (3 * d) / (1 - ρ) := by
      intro v hv
      have hdv := (hmem v d).1 hv
      have hz : ‖(ρ : ℂ) ^ deg v‖ < 1 := by
        rw [norm_pow, hnu]
        exact pow_lt_one₀ h0 hρ1 (hpos v).ne'
      have := norm_sub_sum_range_two_le (hasSum_logLocalFactor (h1 v) (h2 v) hz)
        (norm_powerSum_le (h1 v) (h2 v)) (powerSum_two (pair v)) hz
      simp only [ht]
      rw [hdv, hdiv]
      rw [hdv, norm_pow, hnu] at this
      refine this.trans ?_
      rw [← pow_mul, mul_comm d 3]
      gcongr
      exact norm_pow_deg_le h0 hρ1.le hd0
    calc ∑ v ∈ places d, ‖t v‖ ≤ ∑ _v ∈ places d, 4 / 3 * ρ ^ (3 * d) / (1 - ρ) :=
          sum_le_sum hv
      _ = (places d).card * (4 / 3 * ρ ^ (3 * d) / (1 - ρ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (q : ℝ) ^ d * (4 / 3 * ρ ^ (3 * d) / (1 - ρ)) := by
          gcongr
          exact hcard d
      _ = 8 / 3 * ρ ^ d / (1 - ρ) * ((q : ℝ) ^ d * ρ ^ (2 * d)) := by
          rw [show 3 * d = d + 2 * d by ring, pow_add]
          ring
      _ = 8 / 3 * ρ ^ d / (1 - ρ) := by rw [hqd, mul_one]
  have hB : ∀ d, ∑ v ∈ places d, ‖t v‖ ≤ 2 * (q : ℝ) ^ d * (4 * ρ ^ (N + 1) / (1 - ρ)) := by
    intro d
    have hv : ∀ v ∈ places d, ‖t v‖ ≤ 4 * ρ ^ (N + 1) / (1 - ρ) := by
      intro v _
      have := norm_logLocalFactor_sub_le h1 h2 (u := (ρ : ℂ)) (by rw [hnu]; exact hρ1) N v
        (hpos v)
      rw [hnu] at this
      exact this
    calc ∑ v ∈ places d, ‖t v‖ ≤ ∑ _v ∈ places d, 4 * ρ ^ (N + 1) / (1 - ρ) := sum_le_sum hv
      _ = (places d).card * (4 * ρ ^ (N + 1) / (1 - ρ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (q : ℝ) ^ d * (4 * ρ ^ (N + 1) / (1 - ρ)) := by
          gcongr
          exact hcard d
  have hsplit : ∑ d ∈ range (N + 1), ∑ v ∈ places d, ‖t v‖ =
      ∑ d ∈ (range (N + 1)).filter (fun d => N < 2 * d), ∑ v ∈ places d, ‖t v‖ +
        ∑ d ∈ (range (N + 1)).filter (fun d => ¬ N < 2 * d), ∑ v ∈ places d, ‖t v‖ :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hpart1 : ∑ d ∈ (range (N + 1)).filter (fun d => N < 2 * d), ∑ v ∈ places d, ‖t v‖ ≤
      8 / 3 * ρ / (1 - ρ) ^ 2 := by
    calc ∑ d ∈ (range (N + 1)).filter (fun d => N < 2 * d), ∑ v ∈ places d, ‖t v‖ ≤
          ∑ d ∈ (range (N + 1)).filter (fun d => N < 2 * d), 8 / 3 * ρ ^ d / (1 - ρ) := by
          refine sum_le_sum fun d hd' => ?_
          simp only [mem_filter, mem_range] at hd'
          exact hA d hd'.2 (by omega)
      _ ≤ ∑ d ∈ (range (N + 1)).erase 0, 8 / 3 * ρ ^ d / (1 - ρ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro d hd'
          simp only [mem_filter, mem_range] at hd'
          simp only [mem_erase, mem_range]
          omega
      _ = 8 / 3 / (1 - ρ) * (∑ d ∈ range (N + 1), ρ ^ d - 1) := by
          rw [← sum_erase_add _ _ (mem_range.2 (Nat.succ_pos N))]
          simp only [pow_zero, add_sub_cancel_right]
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          ring
      _ ≤ 8 / 3 / (1 - ρ) * ((1 - ρ)⁻¹ - 1) := by
          gcongr
          exact sum_range_geometric_le h0 hρ1 _
      _ = 8 / 3 * ρ / (1 - ρ) ^ 2 := by
          field_simp
          ring
  have hpart2 : ∑ d ∈ (range (N + 1)).filter (fun d => ¬ N < 2 * d), ∑ v ∈ places d, ‖t v‖ ≤
      16 * ρ / (1 - ρ) := by
    calc ∑ d ∈ (range (N + 1)).filter (fun d => ¬ N < 2 * d), ∑ v ∈ places d, ‖t v‖ ≤
          ∑ d ∈ range (N / 2 + 1), 2 * (q : ℝ) ^ d * (4 * ρ ^ (N + 1) / (1 - ρ)) := by
          refine (sum_le_sum fun d _ => hB d).trans ?_
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro d hd'
          simp only [mem_filter, mem_range] at hd'
          simp only [mem_range]
          omega
      _ = 8 * ρ ^ (N + 1) / (1 - ρ) * ∑ d ∈ range (N / 2 + 1), (q : ℝ) ^ d := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          ring
      _ ≤ 8 * ρ ^ (N + 1) / (1 - ρ) * (2 * (q : ℝ) ^ (N / 2)) := by
          gcongr
          exact sum_range_pow_le hq' _
      _ = 16 * ρ / (1 - ρ) * (ρ ^ (N - 2 * (N / 2)) * ((q : ℝ) ^ (N / 2) * ρ ^ (2 * (N / 2)))) := by
          have : N + 1 = 1 + (N - 2 * (N / 2)) + 2 * (N / 2) := by omega
          rw [this, pow_add, pow_add]
          ring
      _ ≤ 16 * ρ / (1 - ρ) * 1 := by
          rw [hqd, mul_one]
          gcongr
          exact pow_le_one₀ h0 hρ1.le
      _ = 16 * ρ / (1 - ρ) := mul_one _
  calc ‖∑ v ∈ placesUpTo places N, t v‖ ≤ ∑ v ∈ placesUpTo places N, ‖t v‖ := norm_sum_le _ _
    _ = ∑ d ∈ range (N + 1), ∑ v ∈ places d, ‖t v‖ := sum_placesUpTo hmem N _
    _ ≤ 8 / 3 * ρ / (1 - ρ) ^ 2 + 16 * ρ / (1 - ρ) := by
        rw [hsplit]
        exact add_le_add hpart1 hpart2
    _ ≤ 61 := central_constant_le h0 hρ2

include hmem hpos h1 h2 in
theorem norm_prod_central_le {q : ℕ} (hq : 2 ≤ q)
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) {b : ℝ} (hb : 0 < b)
    (hb4 : b ^ 4 = q)
    (hc : ∀ n, 0 < n → ∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * powerSum (pair v) (n / d) =
      -((((b ^ 3 : ℝ) : ℂ)) ^ n + ((b : ℝ) : ℂ) ^ n)) {N : ℕ} :
    ‖∏ v ∈ placesUpTo places N,
        (∏ j, (1 - (((b ^ 2)⁻¹ : ℝ) : ℂ) ^ deg v * eigenvaluesOfPair (pair v) j))⁻¹‖ ≤
      Real.exp (61 - b ^ N / N) := by
  set ρ : ℝ := (b ^ 2)⁻¹ with hρ
  have h0 : 0 ≤ ρ := by positivity
  have hqρ : (q : ℝ) * ρ ^ 2 = 1 := by
    rw [hρ, ← hb4]
    field_simp
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hρ1 : ρ < 1 := by nlinarith
  have hnu : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have hz : ∀ v, ‖(ρ : ℂ) ^ deg v‖ < 1 := fun v => by
    rw [norm_pow, hnu]
    exact pow_lt_one₀ h0 hρ1 (hpos v).ne'
  have hprod : ∏ v ∈ placesUpTo places N,
      (∏ j, (1 - (ρ : ℂ) ^ deg v * eigenvaluesOfPair (pair v) j))⁻¹
      = exp (∑ v ∈ placesUpTo places N, logLocalFactor (pair v) ((ρ : ℂ) ^ deg v)) := by
    rw [Complex.exp_sum]
    exact prod_congr rfl fun v _ => (exp_logLocalFactor (h1 v) (h2 v) (hz v)).symm
  rw [hprod, Complex.norm_exp, sum_logLocalFactor_eq hmem hpos hc N, add_re]
  have hαu : ((b ^ 3 : ℝ) : ℂ) * (ρ : ℂ) = ((b : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    rw [hρ]
    field_simp
  have hβu : ((b : ℝ) : ℂ) * (ρ : ℂ) = ((b⁻¹ : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    rw [hρ]
    field_simp
  have hmain : (-∑ n ∈ range (N + 1), ((((b ^ 3 : ℝ) : ℂ) * (ρ : ℂ)) ^ n / n +
      (((b : ℝ) : ℂ) * (ρ : ℂ)) ^ n / n)).re ≤ -(b ^ N / N) := by
    rw [hαu, hβu]
    have : (-∑ n ∈ range (N + 1), (((b : ℝ) : ℂ) ^ n / n + ((b⁻¹ : ℝ) : ℂ) ^ n / n)) =
        ((-∑ n ∈ range (N + 1), (b ^ n / n + b⁻¹ ^ n / n) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [this, ofReal_re, neg_le_neg_iff]
    have hnn : ∀ n ∈ range (N + 1), 0 ≤ b ^ n / n + b⁻¹ ^ n / n := fun n _ => by positivity
    calc b ^ N / N ≤ b ^ N / N + b⁻¹ ^ N / N := le_add_of_nonneg_right (by positivity)
      _ ≤ ∑ n ∈ range (N + 1), (b ^ n / n + b⁻¹ ^ n / n) :=
        single_le_sum hnn (mem_range.2 (Nat.lt_succ_self N))
  have htail := norm_sum_central_tail_le hmem hpos h1 h2 hq hcard h0 hqρ (N := N)
  refine Real.exp_le_exp.2 ?_
  have := re_le_norm (∑ v ∈ placesUpTo places N, (logLocalFactor (pair v) ((ρ : ℂ) ^ deg v) -
    ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * ((ρ : ℂ) ^ deg v) ^ k / k))
  linarith

end B0111
