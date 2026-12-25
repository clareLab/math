module

public import SelbergOrthogonality.Boundary.LocalSeries
public import SelbergOrthogonality.Boundary.EulerFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

open Real Filter Finset

namespace Selberg.Boundary

theorem prime_power_divisors {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (↑(k + 1 : ℕ) : ℝ) ≤ r / (r - 1) * r ^ k := by
  calc
    _ = ∑ _i ∈ range (k + 1), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ range (k + 1), r ^ i := sum_le_sum fun _ _ => one_le_pow₀ hr.le
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < r - 1), geom_sum_mul, pow_succ']
      exact sub_le_self _ zero_le_one

theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  let r : ℝ := 2 ^ ε
  have hr : 1 < r := one_lt_rpow one_lt_two hε
  let c (p : ℕ) := if p < N then max 1 (r / (r - 1)) else 1
  have hc (p : ℕ) : 1 ≤ c p := by unfold c; split <;> simp
  have hc' (p : ℕ) : 0 < c p := zero_lt_one.trans_le (hc _)
  have hpk (p : ℕ) (hp : p.Prime) (k : ℕ) : (↑(k + 1 : ℕ) : ℝ) ≤ c p * ((p ^ k : ℕ) : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (k : ℝ),
      rpow_mul_natCast (Nat.cast_nonneg p)]
    by_cases ht : p < N
    · apply (prime_power_divisors hr k).trans
      have hb : r ≤ (p : ℝ) ^ ε :=
        rpow_le_rpow zero_le_two (by exact_mod_cast hp.two_le) hε.le
      exact mul_le_mul (by simp [c, ht])
        (pow_le_pow_left₀ (zero_le_one.trans hr.le) hb k) (by positivity) (hc' _).le
    have hb : (2 : ℝ) ≤ (p : ℝ) ^ ε := hN p (le_of_not_gt ht)
    rw [show c p = 1 by simp [c, ht], one_mul]
    apply le_trans _ (pow_le_pow_left₀ zero_le_two hb k)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨∏ p ∈ range N, c p, prod_pos (fun _ _ => hc' _), fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, zero_rpow hε.ne']
  rw [Nat.card_divisors hn, Nat.cast_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun p hp => hpk _ (Nat.prime_of_mem_primeFactors hp) (n.factorization p))).trans
  rw [prod_mul_distrib, finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
    ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = ∏ p ∈ n.primeFactors ∩ range N, c p := by
      symm
      refine prod_subset inter_subset_left ?_
      intro p hp hp'
      have ht : ¬p < N := fun h => hp' (mem_inter.mpr ⟨hp, mem_range.mpr h⟩)
      simp [c, ht]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun _ _ => (hc' _).le) (fun _ _ _ => hc _)

theorem eulerCoeff_norm_le {P : ℕ → PowerSeries ℂ} {K : ℕ}
    (hg : ∀ p : ℕ, p.Prime → CoeffGrowth K (fun e => PowerSeries.coeff e (P p))) {n : ℕ}
    (hn : n ≠ 0) : ‖eulerCoeff P n‖ ≤ (n.divisors.card : ℝ) ^ K := by
  rw [eulerCoeff_apply_of_ne_zero P hn, Nat.card_divisors hn, Finsupp.prod,
    Nat.support_factorization]
  push_cast
  rw [← prod_pow]
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_)
  exact (hg p (Nat.prime_of_mem_primeFactors hp)).2 _

theorem lseriesSummable_of_growth {P : ℕ → PowerSeries ℂ} {K : ℕ}
    (hg : ∀ p : ℕ, p.Prime → CoeffGrowth K (fun e => PowerSeries.coeff e (P p))) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (eulerCoeff P) s := by
  set ε : ℝ := (s.re - 1) / (2 * ((K : ℝ) + 1))
  have hK : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  have hε : 0 < ε := div_pos (by linarith) hK
  have h2 : ε * (2 * ((K : ℝ) + 1)) = s.re - 1 := div_mul_cancel₀ _ hK.ne'
  obtain ⟨C, hC0, hC⟩ := divisor_bound hε
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1 + K * ε) ?_ ⟨C ^ K, fun n hn => ?_⟩
  · have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  · refine (eulerCoeff_norm_le hg hn).trans ?_
    rw [show (1 + (K : ℝ) * ε - 1) = ε * K by ring,
      Real.rpow_mul_natCast (Nat.cast_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n) K

end Selberg.Boundary
