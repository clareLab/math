module

public import B0173.Classification.Bounds
public import B0173.Classification.BipartiteLowerBound
public import B0173.Classification.DisjointPairLowerBound
public import B0173.Classification.KroneckerSwap
public import B0173.Classification.ProductUpperBound

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem sparsificationNumber_eq_of_kronecker {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {M' : TwoQubitMatrix} (h : M' = P ⊗ₖ B ∨ M' = B ⊗ₖ P) :
    sparsificationNumber M' = sparsificationNumber (P ⊗ₖ B) := by
  rcases h with rfl | rfl
  · rfl
  · funext n ε
    exact sparsificationNumber_kronecker_comm B P n ε

theorem div_two_le_sparsificationNumber_kronecker {P B : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) (hB : B.PosSemidef) (hB0 : B ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) : n / 2 ≤ sparsificationNumber (P ⊗ₖ B) n ε := by
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  obtain ⟨v, hv, hBv⟩ := exists_unit_maxEigenvalue hB.1
  refine le_sparsificationNumber (hP.kronecker hB) hε (disjointPairWeight_nonneg n)
    fun w' hw' => ?_
  exact div_two_le_supportCount_of_isSparsifier_disjointPairs hμ (maxEigenvalue_pos hB hB0) hε1
    hp hq hv (dotProduct_mulVec_of_eq_smul hp hPp) (by rw [hPq, dotProduct_zero]) hBv hw'

theorem ceil_le_sparsificationNumber_kronecker {P B : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) (hB : B.PosSemidef) (hB0 : B ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hD : 0 < (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2) :
    ⌈((1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2) /
        ((1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 +
          2 * ε * minEigenvalue B * maxEigenvalue B) * ((n ^ 2 / 4 : ℕ) : ℝ)⌉₊ ≤
      sparsificationNumber (P ⊗ₖ B) n ε := by
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  obtain ⟨u, hu, hBu⟩ := exists_unit_minEigenvalue hB.1
  obtain ⟨v, hv, hBv⟩ := exists_unit_maxEigenvalue hB.1
  refine le_sparsificationNumber (hP.kronecker hB) hε (completeBipartiteWeight_nonneg n)
    fun w' hw' => ?_
  rw [Nat.ceil_le]
  exact (le_supportCount_of_isSparsifier_bipartite hμ (minEigenvalue_nonneg hB)
    (maxEigenvalue_pos hB hB0) hε hD hp hq hu hv (dotProduct_mulVec_of_eq_smul hp hPp)
    (by rw [hPq, dotProduct_zero]) hBu hBv hw').1

theorem mul_ceil_le_sparsificationNumber_kronecker {P B : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) (hB : B.PosSemidef) (hB0 : B ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hD : 0 < (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2) :
    n / 2 * ⌈supportFraction B ε * (n - n / 2 : ℕ)⌉₊ ≤
      sparsificationNumber (P ⊗ₖ B) n ε := by
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  obtain ⟨u, hu, hBu⟩ := exists_unit_minEigenvalue hB.1
  obtain ⟨v, hv, hBv⟩ := exists_unit_maxEigenvalue hB.1
  refine le_sparsificationNumber (hP.kronecker hB) hε (completeBipartiteWeight_nonneg n)
    fun w' hw' => ?_
  exact (le_supportCount_of_isSparsifier_bipartite hμ (minEigenvalue_nonneg hB)
    (maxEigenvalue_pos hB hB0) hε hD hp hq hu hv (dotProduct_mulVec_of_eq_smul hp hPp)
    (by rw [hPq, dotProduct_zero]) hBu hBv hw').2

theorem pos_of_not_posDef_or_lt_threshold {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosSemidef)
    (hB0 : B ≠ 0) {ε : ℝ} (hε1 : ε < 1)
    (h : ¬ B.PosDef ∨ ε < threshold (conditionNumber B)) :
    0 < (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 := by
  have hβ := maxEigenvalue_pos hB hB0
  by_cases hpd : B.PosDef
  · exact (lt_threshold_iff (minEigenvalue_pos hpd)).1 (h.resolve_left (not_not.2 hpd))
  · rw [minEigenvalue_eq_zero hB hpd]
    have : 0 < (1 - ε) * maxEigenvalue B ^ 2 := mul_pos (by linarith) (by positivity)
    linarith

theorem rankOneProductClassification : Statements.RankOneProductClassification := by
  intro M P B hP hr hB hB0 hM ε hε hε1
  rw [sparsificationNumber_eq_of_kronecker hM]
  refine ⟨fun hBpd hT => ?_, fun hcase => ?_⟩
  · have hD := (threshold_le_iff (minEigenvalue_pos hBpd)).1 hT
    refine ⟨1 / 4, 1, by norm_num, one_pos, fun n hn => ⟨?_, ?_⟩⟩
    · have h1 : ((n / 2 : ℕ) : ℝ) ≤ (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) := by
        exact_mod_cast div_two_le_sparsificationNumber_kronecker hP hr hB hB0 hε.le
          hε1
      have h2 : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 4 * (n / 2) := by omega
        exact_mod_cast this
      linarith
    · have h1 : (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) ≤ n := by
        exact_mod_cast sparsificationNumber_kronecker_le hP hBpd hε.le hε1 hD
      linarith
  · have hD := pos_of_not_posDef_or_lt_threshold hB hB0 hε1 hcase
    set D := (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 with hDdef
    have hα := minEigenvalue_nonneg hB
    have hβ := maxEigenvalue_pos hB hB0
    have hden : 0 < D + 2 * ε * minEigenvalue B * maxEigenvalue B := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.le) hα) hβ.le
      linarith
    set c := D / (D + 2 * ε * minEigenvalue B * maxEigenvalue B) with hc
    have hc0 : 0 < c := div_pos hD hden
    refine ⟨c / 8, 1, by positivity, one_pos, fun n hn => ⟨?_, ?_⟩⟩
    · have h1 : c * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          ceil_le_sparsificationNumber_kronecker hP hr hB hB0 hε.le hD)
      have h2 : (n : ℝ) ^ 2 ≤ 8 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
        have hm : 4 ≤ n ^ 2 := by nlinarith
        have : n ^ 2 ≤ 8 * (n ^ 2 / 4) := by
          generalize n ^ 2 = m at hm ⊢
          omega
        exact_mod_cast this
      have h3 : c / 8 * (n : ℝ) ^ 2 ≤ c * ((n ^ 2 / 4 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 hc0.le
        linarith
      linarith
    · have h1 : (sparsificationNumber (P ⊗ₖ B) n ε : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast sparsificationNumber_le_mul_pred (P ⊗ₖ B) n ε
      have h2 : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : n * (n - 1) ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact_mod_cast this
      linarith

end

end B0173
