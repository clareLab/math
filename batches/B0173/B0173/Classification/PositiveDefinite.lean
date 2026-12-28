module

public import B0173.Classification.Bounds
public import B0173.Classification.PositiveDefiniteUpperBound
public import B0173.Classification.DisjointPairBlocks

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

theorem positiveDefiniteClassification : Statements.PositiveDefiniteClassification := by
  intro M hM ε hε hε1
  have hα := minEigenvalue_pos hM
  have hβ : 0 < maxEigenvalue M := hα.trans_le (minEigenvalue_le_maxEigenvalue hM.1)
  refine ⟨fun hT n hn => sparsificationNumber_eq_one_of_threshold_le hM hε.le hε1
    ((threshold_le_iff hα).1 hT) hn, fun hT => ?_⟩
  have hD := (lt_threshold_iff hα).1 hT
  set D := (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 with hDdef
  have hden : 0 < D + 2 * ε * minEigenvalue M * maxEigenvalue M := by
    have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hα) hβ
    linarith
  set c := D / (D + 2 * ε * minEigenvalue M * maxEigenvalue M) with hc
  have hc0 : 0 < c := div_pos hD hden
  set κ := maxEigenvalue M / minEigenvalue M with hκ
  have hκ0 : 0 < κ := div_pos hβ hα
  refine ⟨c / 3, 7200 * κ / ε ^ 2 + 1, by positivity, by positivity, fun n hn => ⟨?_, ?_⟩⟩
  · have h1 : c * ((n / 2 : ℕ) : ℝ) ≤ (sparsificationNumber M n ε : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ceil_le_sparsificationNumber_posDef hM hε.le hD)
    have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast this
    have h3 : c / 3 * (n : ℝ) ≤ c * ((n / 2 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hc0.le
      linarith
    linarith
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : (sparsificationNumber M n ε : ℝ) ≤
        (⌈7200 * κ * n / ε ^ 2⌉₊ : ℝ) := by
      exact_mod_cast sparsificationNumber_le_posDef hM hε hε1 (by omega)
    have h2 : (⌈7200 * κ * n / ε ^ 2⌉₊ : ℝ) < 7200 * κ * n / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : 7200 * κ * n / ε ^ 2 = 7200 * κ / ε ^ 2 * n := by ring
    have h4 : 0 ≤ 7200 * κ / ε ^ 2 := by positivity
    nlinarith

end

end B0173
