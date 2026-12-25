module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Real Finset
namespace Selberg

theorem summable_of_prime_powers {g : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ g n) (hz : g 0 = 0) (h₁ : g 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n)
    (hs : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => g (p ^ j)))
    {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ)
    (hb : ∀ p : ℕ, p.Prime → ∑' j : ℕ, g (p ^ (j + 1)) ≤ D * (p : ℝ) ^ (-(1 + κ))) :
    Summable g := by
  have hr : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + κ))) :=
    summable_nat_rpow.mpr (by linarith)
  refine summable_of_sum_range_le h₀ (c := exp (D * ∑' n : ℕ, (n : ℝ) ^ (-(1 + κ)))) fun N => ?_
  obtain ⟨hS₁, hS₂⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h₁ hm
    (fun hp => (hs _ hp).congr fun j => (Real.norm_of_nonneg (h₀ _)).symm) N
  have hS : Summable ((N.smoothNumbers).indicator g) :=
    summable_subtype_iff_indicator.mp hS₁.of_norm
  calc ∑ i ∈ range N, g i = ∑ i ∈ range N, (N.smoothNumbers).indicator g i := by
        refine sum_congr rfl fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi₀
        · simp [Set.indicator_apply, hz]
        · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hi₀ (mem_range.mp hi))]
    _ ≤ ∑' i, (N.smoothNumbers).indicator g i :=
        hS.sum_le_tsum _ (fun i _ => by
          rw [Set.indicator_apply]
          split_ifs
          exacts [h₀ i, le_rfl])
    _ = ∏ p ∈ N.primesBelow, ∑' j, g (p ^ j) := by
        rw [← _root_.tsum_subtype, hS₂.tsum_eq]
    _ ≤ ∏ p ∈ N.primesBelow, exp (D * (p : ℝ) ^ (-(1 + κ))) := by
        apply prod_le_prod₀ (fun p _ => tsum_nonneg fun j => h₀ _)
        intro p hp
        have hp' := (Nat.mem_primesBelow.mp hp).2
        rw [(hs p hp').tsum_eq_zero_add, pow_zero, h₁, add_comm]
        exact (add_le_add_left (hb p hp') 1).trans (add_one_le_exp _)
    _ = exp (D * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(1 + κ))) := by
        rw [mul_sum, exp_sum]
    _ ≤ _ := by
        gcongr
        exact hr.sum_le_tsum _ (fun n _ => by positivity)

theorem prime_sum_bound {A K η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 2 ≤ x → ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j) →
      (∀ j, u j ≤ K ^ 2 * (x / x ^ (1 + η)) ^ j) →
      (∀ j, u j ≤ ((A + 1) ^ 2 * (x ^ (η / 4)) ^ 2 / x ^ (1 + η)) ^ j) →
      Summable u ∧ ∑' j, u (j + 1) ≤ D * x ^ (-(1 + η / 4)) := by
  set r := (2 : ℝ) ^ (-η)
  have hr₀ : 0 < r := rpow_pos_of_pos two_pos _
  have hr₁ : r < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set P := ((A + 1) ^ 2) ^ (4 / η)
  have hP₀ : 0 < P := rpow_pos_of_pos (by positivity) _
  have hPA : P ^ (η / 4) = (A + 1) ^ 2 := by
    rw [← rpow_mul (by positivity), show 4 / η * (η / 4) = 1 by field_simp, rpow_one]
  refine ⟨max 2 (K ^ 2 / (1 - r) * P ^ (1 + η / 4)), le_max_of_le_left zero_le_two,
    fun x hx u hu hU hR => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hY : x / x ^ (1 + η) = x ^ (-η) := by
    rw [eq_comm, show -η = 1 - (1 + η) by ring, rpow_sub hx₀, rpow_one]
  have hYr : x ^ (-η) ≤ r := rpow_le_rpow_of_nonpos two_pos hx (by linarith)
  have hY₀ : 0 ≤ x ^ (-η) := by positivity
  have hYs : Summable (fun j : ℕ => K ^ 2 * (x ^ (-η)) ^ j) :=
    (summable_geometric_of_lt_one hY₀ (hYr.trans_lt hr₁)).mul_left _
  have hsu : Summable u := hYs.of_nonneg_of_le hu fun j => by rw [← hY]; exact hU j
  refine ⟨hsu, ?_⟩
  have hsu' : Summable (fun j => u (j + 1)) := (summable_nat_add_iff 1).mpr hsu
  have hZ₀ : 0 < x ^ (-(1 + η / 4)) := rpow_pos_of_pos hx₀ _
  by_cases hxP : P ≤ x
  · set Z := x ^ (-(1 + η / 4))
    have hAx : (A + 1) ^ 2 ≤ x ^ (η / 4) := by
      rw [← hPA]
      exact rpow_le_rpow hP₀.le hxP (by positivity)
    have hX : (A + 1) ^ 2 * (x ^ (η / 4)) ^ 2 / x ^ (1 + η) ≤ Z := by
      have he : x ^ (η / 4) * (x ^ (η / 4)) ^ 2 / x ^ (1 + η) = Z := by
        rw [← rpow_natCast, ← rpow_mul hx₀.le, ← rpow_add hx₀, ← rpow_sub hx₀]
        congr 1
        push_cast
        ring
      rw [← he]
      gcongr
    have hZ : Z ≤ 1 / 2 := by
      calc Z ≤ x ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = x⁻¹ := rpow_neg_one x
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hx
    have hg : Summable (fun j : ℕ => Z * (1 / 2) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∑' j, u (j + 1) ≤ ∑' j : ℕ, Z * (1 / 2) ^ j := by
          refine hsu'.tsum_le_tsum (fun j => ?_) hg
          calc u (j + 1) ≤ ((A + 1) ^ 2 * (x ^ (η / 4)) ^ 2 / x ^ (1 + η)) ^ (j + 1) := hR _
            _ ≤ Z ^ (j + 1) := pow_le_pow_left₀ (by positivity) hX _
            _ = Z * Z ^ j := pow_succ' _ _
            _ ≤ Z * (1 / 2) ^ j := by gcongr
      _ = 2 * Z := by rw [tsum_mul_left, tsum_geometric_two]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [not_le] at hxP
    have hg : Summable (fun j : ℕ => K ^ 2 * r ^ j) :=
      (summable_geometric_of_lt_one hr₀.le hr₁).mul_left _
    have hPx : P ^ (-(1 + η / 4)) ≤ x ^ (-(1 + η / 4)) :=
      rpow_le_rpow_of_nonpos hx₀ hxP.le (by linarith)
    have hPP : P ^ (1 + η / 4) * P ^ (-(1 + η / 4)) = 1 := by
      rw [← rpow_add hP₀, add_neg_cancel, rpow_zero]
    calc ∑' j, u (j + 1) ≤ ∑' j : ℕ, K ^ 2 * r ^ j := by
          refine hsu'.tsum_le_tsum (fun j => ?_) hg
          calc u (j + 1) ≤ K ^ 2 * (x / x ^ (1 + η)) ^ (j + 1) := hU _
            _ = K ^ 2 * (x ^ (-η)) ^ (j + 1) := by rw [hY]
            _ ≤ K ^ 2 * (x ^ (-η)) ^ j :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hY₀ (hYr.trans hr₁.le) (Nat.le_succ j)) (by positivity)
            _ ≤ K ^ 2 * r ^ j := by gcongr
      _ = K ^ 2 / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀.le hr₁]; rfl
      _ = K ^ 2 / (1 - r) * P ^ (1 + η / 4) * P ^ (-(1 + η / 4)) := by
          rw [mul_assoc, hPP, mul_one]
      _ ≤ K ^ 2 / (1 - r) * P ^ (1 + η / 4) * x ^ (-(1 + η / 4)) := by
          gcongr
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

theorem prime_power_weight {p : ℕ} (hp : 0 < p) {η : ℝ} (j : ℕ) {v W T : ℝ}
    (h : v ≤ W * T ^ j) :
    v / ((p ^ j : ℕ) : ℝ) ^ (1 + η) ≤ W * (T / (p : ℝ) ^ (1 + η)) ^ j := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [Nat.cast_pow, ← rpow_natCast_mul hp₀.le, mul_comm (j : ℝ), rpow_mul_natCast hp₀.le,
    div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

end Selberg
