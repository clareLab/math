module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0142

open Real

theorem sq_sub_mul_div_le {M S p : ℝ} (hM0 : 0 ≤ M) (hMS : M ≤ S) (hS : 0 < S) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (M - p * S) ^ 2 / S ≤ S := by
  rw [div_le_iff₀ hS]
  have h1 : M - p * S ≤ S := by nlinarith
  have h2 : -S ≤ M - p * S := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ S + (M - p * S))]

theorem sq_sub_mul_div_le_min {M S p : ℝ} (hM0 : 0 ≤ M) (hMS : M ≤ S) (hS : 0 < S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (M - p * S) ^ 2 / S ≤ 4 * (min M 2 - p) ^ 2 + 4 * |S - 1| := by
  rcases le_or_gt S 2 with hS2 | hS2
  · rw [min_eq_left (hMS.trans hS2)]
    have hq0 : 0 ≤ M / S := div_nonneg hM0 hS.le
    have hq1 : M / S ≤ 1 := (div_le_one hS).2 hMS
    have e : (M - p * S) ^ 2 / S = S * (M / S - p) ^ 2 := by
      field_simp
    have hqM : M / S - M = M / S * (1 - S) := by
      field_simp
    have habs : |S - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : (M / S - M) ^ 2 ≤ |S - 1| := by
      rw [hqM, mul_pow]
      have h4 : (M / S) ^ 2 ≤ 1 := by nlinarith
      have h5 : (1 - S) ^ 2 = |S - 1| ^ 2 := by rw [sq_abs]; ring
      have h6 : |S - 1| ^ 2 ≤ |S - 1| := by nlinarith [abs_nonneg (S - 1)]
      nlinarith [sq_nonneg (1 - S)]
    rw [e]
    have h7 : S * (M / S - p) ^ 2 ≤ 2 * (M / S - p) ^ 2 :=
      mul_le_mul_of_nonneg_right hS2 (sq_nonneg _)
    nlinarith [sq_nonneg ((M / S - M) - (M - p))]
  · have h1 := sq_sub_mul_div_le hM0 hMS hS hp0 hp1
    rw [abs_of_pos (by linarith : 0 < S - 1)]
    nlinarith [sq_nonneg (min M 2 - p)]

theorem sq_min_sub_le {F p u h : ℝ} (hF : 0 ≤ F) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (hh : 0 ≤ h) (hFp : |F - p| ≤ u + h) : (min F 2 - p) ^ 2 ≤ 2 * u ^ 2 + 4 * h := by
  have hm1 : |min F 2 - p| ≤ |F - p| := by
    rcases le_total F 2 with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hm2 : |min F 2 - p| ≤ 2 := by
    rw [abs_le]
    constructor
    · have := le_min hF (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    · have := min_le_right F 2
      linarith
  have hk : |min F 2 - p| ≤ u + min h 2 := by
    rcases le_total h 2 with h2 | h2
    · rw [min_eq_left h2]
      exact hm1.trans hFp
    · rw [min_eq_right h2]
      linarith
  have hk0 : 0 ≤ min h 2 := le_min hh (by norm_num)
  have hk2 : min h 2 ≤ 2 := min_le_right h 2
  have hkh : min h 2 ≤ h := min_le_left h 2
  have hsq : (min F 2 - p) ^ 2 ≤ (u + min h 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  nlinarith [sq_nonneg (u - min h 2)]

theorem sq_pair_bound_le {K p η z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    (K * (√(p * η) + η) * (1 + |z|)) ^ 2 ≤ 8 * K ^ 2 * η * (1 + z ^ 2) := by
  have hs := sq_sqrt (mul_nonneg hp0 hη0)
  have h1 : (√(p * η) + η) ^ 2 ≤ 4 * η := by
    nlinarith [sq_nonneg (√(p * η) - η), mul_nonneg (sub_nonneg.2 hp1) hη0,
      mul_nonneg hη0 (sub_nonneg.2 hη1)]
  have h2 : (1 + |z|) ^ 2 ≤ 2 * (1 + z ^ 2) := by
    nlinarith [sq_abs z, sq_nonneg (1 - |z|)]
  have e : (K * (√(p * η) + η) * (1 + |z|)) ^ 2 =
      K ^ 2 * ((√(p * η) + η) ^ 2 * (1 + |z|) ^ 2) := by ring
  rw [e]
  have h3 : (√(p * η) + η) ^ 2 * (1 + |z|) ^ 2 ≤ (4 * η) * (2 * (1 + z ^ 2)) :=
    mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
  nlinarith [h4]

end B0142
