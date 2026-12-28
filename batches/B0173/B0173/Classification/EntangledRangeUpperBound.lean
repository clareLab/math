module

public import B0173.Classification.PositiveDefinite
public import B0173.Classification.RankOneProduct
public import B0173.Classification.NonRedundancyBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0173

open Finset Matrix Filter Topology
open scoped ComplexOrder Kronecker

noncomputable section

def EntangledRangeUpperBound : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ¬ M.PosDef →
    (¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 2 ≤ n →
      (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2

theorem one_le_log_two_mul {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (4 : ℝ) ≤ 2 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

theorem log_pow_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) ^ 8 :=
  Even.pow_nonneg ⟨4, by norm_num⟩ _

theorem exists_log_pow_lt (c C : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 2 ≤ n ∧ C * Real.log (2 * n) ^ 8 < c * n := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have h3 := h1.comp h2
  have hC1 : 0 < |C| + 1 := by positivity
  have hpos : 0 < c / (2 * (|C| + 1)) := by positivity
  obtain ⟨n, hn, hn2⟩ := ((h3.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 2)).exists
  simp only [Function.comp_apply, one_mul, add_zero] at hn
  refine ⟨n, hn2, ?_⟩
  have hnpos : (0 : ℝ) < 2 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  rw [div_lt_iff₀ hnpos] at hn
  have hL := log_pow_nonneg n
  calc C * Real.log (2 * n) ^ 8 ≤ |C| * Real.log (2 * n) ^ 8 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hL
    _ ≤ (|C| + 1) * Real.log (2 * n) ^ 8 := by nlinarith
    _ < (|C| + 1) * (c / (2 * (|C| + 1)) * (2 * n)) := mul_lt_mul_of_pos_left hn hC1
    _ = c * n := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_iff (by positivity)]
      ring

theorem entangledRangeClassification_of_upperBound (h : EntangledRangeUpperBound) :
    Statements.EntangledRangeClassification := by
  intro M hM hM0 hpd hprod ε hε hε1
  obtain ⟨C, hC, hCb⟩ := h M hM hM0 hpd hprod
  refine ⟨1 / 3, C, by norm_num, hC, fun n hn => ⟨?_, hCb ε hε hε1 n hn⟩⟩
  have h1 : ((n / 2 : ℕ) : ℝ) ≤ sparsificationNumber M n ε := by
    exact_mod_cast div_two_le_sparsificationNumber_singular hM hM0 hpd hε.le hε1
  have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  linarith

theorem explicitClassification_of_upperBound (h : EntangledRangeUpperBound) :
    Statements.ExplicitClassification := by
  refine ⟨fun M hM ε hε hε1 n hn => ?_, fun M P B hP hr hB hB0 hM ε hε hε1 n hn => ?_,
    fun M hM hM0 hpd hprod => ?_⟩
  · dsimp only
    have hα := minEigenvalue_pos hM
    refine ⟨by exact_mod_cast sparsificationNumber_le_posDef hM hε hε1 (by omega), fun hT => ?_⟩
    exact ceil_le_sparsificationNumber_posDef hM hε.le ((lt_threshold_iff hα).1 hT)
  · dsimp only
    rw [sparsificationNumber_eq_of_kronecker hM]
    refine ⟨fun hBpd hT => ⟨div_two_le_sparsificationNumber_kronecker hP hr hB hB0 hε.le hε1,
      sparsificationNumber_kronecker_le hP hBpd hε.le hε1
        ((threshold_le_iff (minEigenvalue_pos hBpd)).1 hT)⟩, fun hcase => ⟨?_, ?_⟩⟩
    · exact ceil_le_sparsificationNumber_kronecker hP hr hB hB0 hε.le
        (pos_of_not_posDef_or_lt_threshold hB hB0 hε1 hcase)
    · exact sparsificationNumber_le_mul_pred _ n ε
  · obtain ⟨C, hC, hCb⟩ := h M hM hM0 hpd hprod
    exact ⟨C, hC, fun ε hε hε1 n hn =>
      ⟨div_two_le_sparsificationNumber_singular hM hM0 hpd hε.le hε1, hCb ε hε hε1 n hn⟩⟩

theorem sq_le_eight_mul_div_four {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 8 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have hm : 4 ≤ n ^ 2 := by nlinarith
  have : n ^ 2 ≤ 8 * (n ^ 2 / 4) := by
    generalize n ^ 2 = m at hm ⊢
    omega
  exact_mod_cast this

theorem exists_separation_coefficient {M : TwoQubitMatrix} {ε : ℝ}
    (hε : 0 < ε) (_hε1 : ε < 1)
    (hN : (M.PosDef ∧ ε < threshold (conditionNumber M)) ∨
      ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
        (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B)) :
    ∃ c : ℝ, IsSeparationCoefficient M ε c ∧ 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * n * nonRedundancyNumber M n ≤ sparsificationNumber M n ε := by
  rcases hN with ⟨hpd, hT⟩ | ⟨P, B, hP, hr, hB, hMPB, hT⟩
  · have hα := minEigenvalue_pos hpd
    have hβ : 0 < maxEigenvalue M := hα.trans_le (minEigenvalue_le_maxEigenvalue hpd.1)
    have hD := (lt_threshold_iff hα).1 hT
    set D := (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 with hDdef
    have hden : 0 < D + 2 * ε * minEigenvalue M * maxEigenvalue M := by
      have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hα) hβ
      linarith
    set c := D / (D + 2 * ε * minEigenvalue M * maxEigenvalue M) with hc
    have hc0 : 0 < c := div_pos hD hden
    refine ⟨c / 3, Or.inl ⟨hpd, hT, rfl⟩, by positivity, fun n hn => ?_⟩
    rw [nonRedundancyNumber_posDef hpd hn, Nat.cast_one, mul_one]
    have h1 : c * ((n / 2 : ℕ) : ℝ) ≤ (sparsificationNumber M n ε : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ceil_le_sparsificationNumber_posDef hpd hε.le hD)
    have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast this
    have h3 : c / 3 * (n : ℝ) ≤ c * ((n / 2 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hc0.le
      linarith
    linarith
  · have hB0 : B ≠ 0 := ne_zero_of_posDef hB
    have hα := minEigenvalue_pos hB
    have hβ : 0 < maxEigenvalue B := hα.trans_le (minEigenvalue_le_maxEigenvalue hB.1)
    have hD := (lt_threshold_iff hα).1 hT
    set D := (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 with hDdef
    have hden : 0 < D + 2 * ε * minEigenvalue B * maxEigenvalue B := by
      have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hα) hβ
      linarith
    set c := D / (D + 2 * ε * minEigenvalue B * maxEigenvalue B) with hc
    have hc0 : 0 < c := div_pos hD hden
    have hR : nonRedundancyNumber M = nonRedundancyNumber (P ⊗ₖ B) := by
      rcases hMPB with rfl | rfl
      · rfl
      · funext n
        exact nonRedundancyNumber_kronecker_comm B P n
    refine ⟨2 * c / 9, Or.inr ⟨P, B, hP, hr, hB, hMPB, hT, rfl⟩, by positivity, fun n hn => ?_⟩
    rw [sparsificationNumber_eq_of_kronecker hMPB, hR,
      nonRedundancyNumber_kronecker_posDef hP hr hB hn]
    have h1 : c * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        ceil_le_sparsificationNumber_kronecker hP hr hB.posSemidef hB0 hε.le hD)
    have h2 : 2 * (n : ℝ) ^ 2 ≤ 9 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
      have h : 2 * n ^ 2 ≤ 9 * (n ^ 2 / 4) := by
        by_cases h6 : 6 ≤ n
        · have hs : 36 ≤ n ^ 2 := by nlinarith
          omega
        · interval_cases n <;> decide
      exact_mod_cast h
    have h3 : 2 * c / 9 * (n : ℝ) ^ 2 ≤ c * ((n ^ 2 / 4 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hc0.le
      linarith
    nlinarith

theorem le_sparsificationNumber_mul_nonRedundancyNumber {M : TwoQubitMatrix} {ε : ℝ}
    (hε : 0 < ε) (_hε1 : ε < 1)
    (hN : (M.PosDef ∧ ε < threshold (conditionNumber M)) ∨
      ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
        (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * n * nonRedundancyNumber M n ≤ sparsificationNumber M n ε := by
  obtain ⟨c, _, hc, h⟩ := exists_separation_coefficient hε _hε1 hN
  exact ⟨c, hc, h⟩

theorem sparsificationVersusNonRedundancy_of_upperBound (h : EntangledRangeUpperBound) :
    Statements.SparsificationVersusNonRedundancy := by
  intro M hM hM0 ε hε hε1
  dsimp only
  refine ⟨fun hpd n hn => nonRedundancyNumber_posDef hpd hn, ⟨fun hY hN => ?_, fun hnN => ?_⟩,
    le_sparsificationNumber_mul_nonRedundancyNumber hε hε1⟩
  · obtain ⟨C, hC⟩ := hY
    obtain ⟨c, hc, hcb⟩ := le_sparsificationNumber_mul_nonRedundancyNumber hε hε1 hN
    obtain ⟨n, hn, hlt⟩ := exists_log_pow_lt c C hc
    have h1 := hC n hn
    have h2 := hcb n hn
    have hR : (1 : ℝ) ≤ nonRedundancyNumber M n := by
      exact_mod_cast one_le_nonRedundancyNumber hM0 hn
    have h3 := mul_lt_mul_of_pos_right hlt (by linarith : (0 : ℝ) < nonRedundancyNumber M n)
    linarith
  · have hL1 : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) ≤ Real.log (2 * n) ^ 8 := fun n hn =>
      one_le_pow₀ (one_le_log_two_mul hn)
    by_cases hpd : M.PosDef
    · have hT : threshold (conditionNumber M) ≤ ε := by
        by_contra hlt
        exact hnN (Or.inl ⟨hpd, not_le.1 hlt⟩)
      refine ⟨1, fun n hn => ?_⟩
      rw [sparsificationNumber_eq_one_of_threshold_le hpd hε.le hε1
        ((threshold_le_iff (minEigenvalue_pos hpd)).1 hT) hn, nonRedundancyNumber_posDef hpd hn]
      have := hL1 n hn
      push_cast
      linarith
    · by_cases hprod : ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧
          B.PosSemidef ∧ (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)
      · obtain ⟨P, B, hP, hr, hB, hMPB⟩ := hprod
        have hB0 : B ≠ 0 := by
          rintro rfl
          apply hM0
          rcases hMPB with rfl | rfl <;> simp
        have hS := sparsificationNumber_eq_of_kronecker hMPB
        have hR : nonRedundancyNumber M = nonRedundancyNumber (P ⊗ₖ B) := by
          rcases hMPB with rfl | rfl
          · rfl
          · funext n
            exact nonRedundancyNumber_kronecker_comm B P n
        by_cases hBpd : B.PosDef
        · have hT : threshold (conditionNumber B) ≤ ε := by
            by_contra hlt
            exact hnN (Or.inr ⟨P, B, hP, hr, hBpd, hMPB, not_le.1 hlt⟩)
          refine ⟨1, fun n hn => ?_⟩
          rw [hS, hR, nonRedundancyNumber_kronecker_posDef hP hr hBpd hn]
          have h1 : (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) ≤ n := by
            exact_mod_cast sparsificationNumber_kronecker_le hP hBpd hε.le hε1
              ((threshold_le_iff (minEigenvalue_pos hBpd)).1 hT)
          have hL := hL1 n hn
          have hn0 : (0 : ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hL hn0]
        · have hrB := rank_eq_one_of_not_posDef hB hB0 hBpd
          refine ⟨8, fun n hn => ?_⟩
          rw [hS, hR]
          have h1 : (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
            exact_mod_cast sparsificationNumber_le_mul_pred _ n ε
          have h2 : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : n * (n - 1) ≤ n ^ 2 := by
              rw [sq]
              exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            exact_mod_cast this
          have h3 := sq_le_eight_mul_div_four hn
          have h4 : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ nonRedundancyNumber (P ⊗ₖ B) n := by
            exact_mod_cast le_nonRedundancyNumber_bipartite hP hr hB hrB
          have hL := hL1 n hn
          have hR0 : (0 : ℝ) ≤ nonRedundancyNumber (P ⊗ₖ B) n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hL hR0]
      · obtain ⟨C, hC, hCb⟩ := h M hM hM0 hpd hprod
        refine ⟨3 * C / ε ^ 2, fun n hn => ?_⟩
        have h1 := hCb ε hε hε1 n hn
        have h2 : ((n / 2 : ℕ) : ℝ) ≤ nonRedundancyNumber M n := by
          exact_mod_cast div_two_le_nonRedundancyNumber hM hM0 hpd
        have h3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
          have : n ≤ 3 * (n / 2) := by omega
          exact_mod_cast this
        have hcoef : 0 ≤ C * Real.log (2 * n) ^ 8 / ε ^ 2 :=
          div_nonneg (mul_nonneg hC.le (log_pow_nonneg n)) (by positivity)
        calc (sparsificationNumber M n ε : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2 := h1
          _ = C * Real.log (2 * n) ^ 8 / ε ^ 2 * n := by ring
          _ ≤ C * Real.log (2 * n) ^ 8 / ε ^ 2 * (3 * nonRedundancyNumber M n) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoef
          _ = 3 * C / ε ^ 2 * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n := by ring

end

end B0173
