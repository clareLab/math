module

public import B0207.Metric.Dyadic
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace B0207

noncomputable section

theorem exists_two_zpow_sqrt {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ k : ℤ, Real.sqrt |τ| ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * Real.sqrt |τ| := by
  have hs : 0 < Real.sqrt |τ| := Real.sqrt_pos.mpr (abs_pos.mpr hτ)
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hs (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2.le, ?_⟩
  rw [zpow_add_one₀ (two_ne_zero' ℝ)]
  linarith

theorem exists_dyadic_path {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (hh : h ∈ dyadicPoints) :
    ∃ p : List (Fin 2 × ℝ), (∀ s ∈ p, s.2 ∈ dyadicRationals) ∧
      heisenbergMul g (pathProduct p) = h ∧ pathLength p ≤ 14 * heisenbergDist g h := by
  set q := heisenbergMul (heisenbergInv g) h with hq
  have hqd : q ∈ dyadicPoints :=
    heisenbergMul_mem_dyadicPoints (heisenbergInv_mem_dyadicPoints hg) hh
  obtain ⟨hu, hv, hw⟩ := hqd
  set u := q.1
  set v := q.2.1
  set w := q.2.2
  have hgq : heisenbergMul g q = h := heisenbergMul_inv_cancel_left g h
  have hnorm : max (max |u| |v|) (Real.sqrt |w|) ≤ heisenbergDist g h :=
    homogeneousNorm_le_heisenbergDist g h
  have hu' : |u| ≤ heisenbergDist g h := (le_max_left _ _).trans ((le_max_left _ _).trans hnorm)
  have hv' : |v| ≤ heisenbergDist g h := (le_max_right _ _).trans ((le_max_left _ _).trans hnorm)
  have hw' : Real.sqrt |w| ≤ heisenbergDist g h := (le_max_right _ _).trans hnorm
  have hsq := sqrt_abs_sub_mul_le u v w
  set τ := w - u * v
  have hτd : τ ∈ dyadicRationals := sub_mem_dyadicRationals hw (mul_mem_dyadicRationals hu hv)
  have hqe : q = (u, v, w) := rfl
  by_cases hτ : τ = 0
  · refine ⟨[(0, u), (1, v)], ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hu
      · exact hv
    · rw [← hgq, hqe]
      congr 1
      simp only [pathProduct_cons, pathProduct_nil, heisenbergMul_zero]
      rw [horizontalStep_zero_mul_one]
      have : w = u * v := by linarith [sub_eq_zero.mp hτ]
      rw [this]
    · simp only [pathLength_cons, pathLength_nil, add_zero]
      linarith [heisenbergDist_nonneg g h]
  · obtain ⟨k, hk1, hk2⟩ := exists_two_zpow_sqrt hτ
    set a : ℝ := (2 : ℝ) ^ k
    have ha : 0 < a := zpow_pos two_pos k
    set σ : ℝ := τ / a
    have hσd : σ ∈ dyadicRationals := by
      have : σ = τ * (2 : ℝ) ^ (-k) := by
        simp only [σ, a, zpow_neg, div_eq_mul_inv]
      rw [this]
      exact mul_mem_dyadicRationals hτd (two_zpow_mem_dyadicRationals _)
    have had : a ∈ dyadicRationals := two_zpow_mem_dyadicRationals k
    have haσ : a * σ = τ := by
      simp only [σ]
      field_simp
    have hσle : |σ| ≤ Real.sqrt |τ| := by
      simp only [σ]
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      have hs0 := Real.sqrt_nonneg |τ|
      have := Real.mul_self_sqrt (abs_nonneg τ)
      nlinarith
    refine ⟨[(0, u), (1, v), (0, a), (1, σ), (0, -a), (1, -σ)], ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact had
      · exact hσd
      · exact neg_mem_dyadicRationals had
      · exact neg_mem_dyadicRationals hσd
    · rw [← hgq, hqe]
      congr 1
      simp only [pathProduct_cons, pathProduct_nil, heisenbergMul_zero]
      rw [commutator_horizontalStep, haσ, ← heisenbergMul_assoc, horizontalStep_zero_mul_one,
        heisenbergMul_centralElement]
      simp only [τ]
      ring_nf
    · simp only [pathLength_cons, pathLength_nil, add_zero, abs_neg, abs_of_pos ha]
      have hd0 := heisenbergDist_nonneg g h
      linarith

end

end B0207
