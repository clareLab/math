module

public import B0111.LocalFactor
public import B0111.Regrouping
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset Filter Topology

variable {ι : Type*} [DecidableEq ι] {deg : ι → ℕ} {places : ℕ → Finset ι}
  (hmem : ∀ v d, v ∈ places d ↔ deg v = d) (hpos : ∀ v, 0 < deg v)
  {pair : ι → ℂ × ℂ} (h1 : ∀ v, ‖(pair v).1‖ = 1) (h2 : ∀ v, ‖(pair v).2‖ = 1) {α β : ℂ}
  (hc : ∀ n, 0 < n →
    ∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * powerSum (pair v) (n / d) = -(α ^ n + β ^ n))

include hmem hpos hc in
theorem sum_logLocalFactor_eq {u : ℂ} (N : ℕ) :
    ∑ v ∈ placesUpTo places N, logLocalFactor (pair v) (u ^ deg v) =
      -∑ n ∈ range (N + 1), ((α * u) ^ n / n + (β * u) ^ n / n) +
        ∑ v ∈ placesUpTo places N, (logLocalFactor (pair v) (u ^ deg v) -
          ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * (u ^ deg v) ^ k / k) := by
  have hcore := sum_placesUpTo_sum_range hmem hpos (fun v k => powerSum (pair v) k) u N
  have hmain : ∑ n ∈ range (N + 1),
      (∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * powerSum (pair v) (n / d)) * u ^ n / n =
        -∑ n ∈ range (N + 1), ((α * u) ^ n / n + (β * u) ^ n / n) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [hc n hn]
    ring
  rw [← hmain, ← hcore, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  ring

theorem norm_pow_deg_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {d : ℕ} (hd : 0 < d) : ρ ^ d ≤ ρ := by
  calc ρ ^ d ≤ ρ ^ 1 := pow_le_pow_of_le_one h0 h1 hd
    _ = ρ := pow_one ρ

theorem lt_mul_div_add_one {N d : ℕ} (hd : 0 < d) : N + 1 ≤ d * (N / d + 1) := by
  have := Nat.lt_div_mul_add (a := N) hd
  rw [mul_add, mul_one, mul_comm]
  omega

omit [DecidableEq ι] in
include h1 h2 in
theorem norm_logLocalFactor_sub_le {u : ℂ} (hu : ‖u‖ < 1) (N : ℕ) (v : ι) (hv : 0 < deg v) :
    ‖logLocalFactor (pair v) (u ^ deg v) -
        ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * (u ^ deg v) ^ k / k‖ ≤
      4 * ‖u‖ ^ (N + 1) / (1 - ‖u‖) := by
  have hz : ‖u ^ deg v‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg u) hu hv.ne'
  refine (norm_sub_sum_range_le (hasSum_logLocalFactor (h1 v) (h2 v) hz)
    (norm_powerSum_le (h1 v) (h2 v)) hz _).trans ?_
  rw [norm_pow, ← pow_mul]
  have hρ0 := norm_nonneg u
  have hdn : ‖u‖ ^ deg v ≤ ‖u‖ := norm_pow_deg_le hρ0 hu.le hv
  have hnum : ‖u‖ ^ (deg v * (N / deg v + 1)) ≤ ‖u‖ ^ (N + 1) :=
    pow_le_pow_of_le_one hρ0 hu.le (lt_mul_div_add_one hv)
  have hden : 0 < 1 - ‖u‖ := by linarith
  have h1' : 1 - ‖u‖ ≤ 1 - ‖u‖ ^ deg v := by linarith
  exact div_le_div₀ (by positivity) (by linarith [hnum]) hden h1'

include hmem in
theorem card_placesUpTo_le {q : ℕ} (hq : 2 ≤ q)
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) (N : ℕ) :
    ((placesUpTo places N).card : ℝ) ≤ 4 * (q : ℝ) ^ N := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  calc ((placesUpTo places N).card : ℝ) = ∑ d ∈ range (N + 1), ((places d).card : ℝ) := by
        rw [placesUpTo, card_biUnion (places_pairwiseDisjoint hmem _)]
        push_cast
        rfl
    _ ≤ ∑ d ∈ range (N + 1), 2 * (q : ℝ) ^ d := sum_le_sum fun d _ => hcard d
    _ = 2 * ∑ d ∈ range (N + 1), (q : ℝ) ^ d := by rw [mul_sum]
    _ ≤ 2 * (2 * (q : ℝ) ^ N) := by gcongr; exact sum_range_pow_le hq' N
    _ = 4 * (q : ℝ) ^ N := by ring

include hmem hpos h1 h2 hc in
theorem hasProd_localFactors {q : ℕ} (hq : 2 ≤ q)
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) (hα : ‖α‖ ≤ q) (hβ : ‖β‖ ≤ q)
    {u : ℂ} (hu : ‖u‖ < 1 / q) :
    HasProd (fun v => (∏ j, (1 - u ^ deg v * eigenvaluesOfPair (pair v) j))⁻¹)
      ((1 - α * u) * (1 - β * u)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set ρ := ‖u‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg u
  have hqρ : q * ρ < 1 := by
    have := (lt_div_iff₀ hq0).1 hu
    linarith
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [lt_div_iff₀ hq0] at hu
    nlinarith
  have hρ1 : ρ < 1 := by linarith
  set w : ι → ℂ := fun v => logLocalFactor (pair v) (u ^ deg v) with hw
  have hzv : ∀ v, ‖u ^ deg v‖ ≤ ρ := fun v => by
    rw [norm_pow]
    exact norm_pow_deg_le hρ0 hρ1.le (hpos v)
  have hsum : Summable w := by
    refine Summable.of_norm_bounded ((summable_pow_deg hmem hcard hρ0 hqρ).mul_left 6) fun v => ?_
    have := norm_logLocalFactor_le (h1 v) (h2 v) ((hzv v).trans hρ2)
    rw [norm_pow] at this
    exact this
  set T := ∑' v, w v
  have hT := hsum.hasSum
  have hprod :
      HasProd (fun v => (∏ j, (1 - u ^ deg v * eigenvaluesOfPair (pair v) j))⁻¹) (exp T) := by
    have := hT.cexp
    convert this using 1
    funext v
    simp only [Function.comp_apply, hw]
    rw [exp_logLocalFactor (h1 v) (h2 v) ((hzv v).trans_lt hρ1)]
  have hlim1 : Tendsto (fun N => ∑ v ∈ placesUpTo places N, w v) atTop (𝓝 T) := by
    have htend : Tendsto (placesUpTo places) atTop atTop :=
      tendsto_atTop_finset_of_monotone (placesUpTo_mono hmem)
        fun v => ⟨deg v, (mem_placesUpTo hmem).2 le_rfl⟩
    have h := hT
    unfold HasSum at h
    exact h.comp htend
  have hαu : ‖α * u‖ < 1 := by
    rw [norm_mul]
    calc ‖α‖ * ρ ≤ q * ρ := mul_le_mul_of_nonneg_right hα hρ0
      _ < 1 := hqρ
  have hβu : ‖β * u‖ < 1 := by
    rw [norm_mul]
    calc ‖β‖ * ρ ≤ q * ρ := mul_le_mul_of_nonneg_right hβ hρ0
      _ < 1 := hqρ
  have hmainlim : Tendsto (fun N => -∑ n ∈ range (N + 1), ((α * u) ^ n / n + (β * u) ^ n / n))
      atTop (𝓝 (log (1 - α * u) + log (1 - β * u))) := by
    have hs := (hasSum_taylorSeries_neg_log hαu).add (hasSum_taylorSeries_neg_log hβu)
    have := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).neg
    convert this using 2
    · simp
    · ring
  have htail : Tendsto (fun N => ∑ v ∈ placesUpTo places N, (logLocalFactor (pair v) (u ^ deg v) -
      ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * (u ^ deg v) ^ k / k)) atTop (𝓝 0) := by
    have hb : ∀ N, ‖∑ v ∈ placesUpTo places N, (logLocalFactor (pair v) (u ^ deg v) -
        ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * (u ^ deg v) ^ k / k)‖ ≤
          16 * ρ / (1 - ρ) * ((q : ℝ) * ρ) ^ N := fun N => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ placesUpTo places N, ‖logLocalFactor (pair v) (u ^ deg v) -
            ∑ k ∈ range (N / deg v + 1), powerSum (pair v) k * (u ^ deg v) ^ k / k‖ ≤
            ∑ _v ∈ placesUpTo places N, 4 * ρ ^ (N + 1) / (1 - ρ) :=
          sum_le_sum fun v _ => norm_logLocalFactor_sub_le h1 h2 hρ1 N v (hpos v)
        _ = (placesUpTo places N).card * (4 * ρ ^ (N + 1) / (1 - ρ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ 4 * (q : ℝ) ^ N * (4 * ρ ^ (N + 1) / (1 - ρ)) := by
          gcongr
          exact card_placesUpTo_le hmem hq hcard N
        _ = 16 * ρ / (1 - ρ) * ((q : ℝ) * ρ) ^ N := by rw [mul_pow, pow_succ]; ring
    have h0 : Tendsto (fun N => 16 * ρ / (1 - ρ) * ((q : ℝ) * ρ) ^ N) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqρ).const_mul
        (16 * ρ / (1 - ρ))
      simpa using this
    exact squeeze_zero_norm hb h0
  have hlim2 : Tendsto (fun N => ∑ v ∈ placesUpTo places N, w v) atTop
      (𝓝 (log (1 - α * u) + log (1 - β * u))) := by
    have := hmainlim.add htail
    rw [add_zero] at this
    refine this.congr fun N => ?_
    exact (sum_logLocalFactor_eq hmem hpos hc N).symm
  have hTeq := tendsto_nhds_unique hlim1 hlim2
  rw [hTeq, exp_add] at hprod
  have hne1 : 1 - α * u ≠ 0 := by
    intro h
    have : α * u = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hαu
    exact lt_irrefl _ hαu
  have hne2 : 1 - β * u ≠ 0 := by
    intro h
    have : β * u = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hβu
    exact lt_irrefl _ hβu
  rwa [exp_log hne1, exp_log hne2] at hprod

end B0111
