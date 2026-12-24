module

public import B0088.Sparsification.Iteration

@[expose] public section

namespace B0088

open Finset

theorem exp_neg_two_mul_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    Real.exp (-(2 * a)) ≤ 1 - a := by
  have h1 := Real.add_one_le_exp (2 * a)
  have h2 : Real.exp (-(2 * a)) * Real.exp (2 * a) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-(2 * a)) := Real.exp_pos _
  nlinarith

theorem one_add_le_exp_two_mul {a : ℝ} (ha0 : 0 ≤ a) : 1 + a ≤ Real.exp (2 * a) := by
  have := Real.add_one_le_exp (2 * a)
  linarith

theorem exp_half_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : Real.exp (ε / 2) ≤ 1 + ε := by
  have h1 := Real.add_one_le_exp (-(ε / 2))
  have h2 : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (ε / 2) := Real.exp_pos _
  nlinarith

theorem le_exp_neg_half {ε : ℝ} (hε0 : 0 < ε) : 1 - ε ≤ Real.exp (-(ε / 2)) := by
  have := Real.add_one_le_exp (-(ε / 2))
  linarith

noncomputable def sparsificationPotential (B M₁ y : ℝ) : ℝ :=
  B * (1 / √M₁ - 1 / √(max y M₁))

theorem sparsificationPotential_nonneg {B M₁ : ℝ} (hB : 0 ≤ B) (hM : 0 < M₁) (y : ℝ) :
    0 ≤ sparsificationPotential B M₁ y := by
  refine mul_nonneg hB (sub_nonneg.mpr ?_)
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hM)
    (Real.sqrt_le_sqrt (le_max_right _ _))

theorem sparsificationPotential_mono {B M₁ : ℝ} (hB : 0 ≤ B) (hM : 0 < M₁) {y y' : ℝ}
    (h : y ≤ y') : sparsificationPotential B M₁ y ≤ sparsificationPotential B M₁ y' := by
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hB
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le hM (le_max_right _ _)))
    (Real.sqrt_le_sqrt (max_le_max h le_rfl))

theorem sparsificationPotential_le {B M₁ : ℝ} (hB : 0 ≤ B) (hM : 0 < M₁) (y : ℝ) :
    sparsificationPotential B M₁ y ≤ B * (1 / √M₁) := by
  refine mul_le_mul_of_nonneg_left ?_ hB
  have : 0 ≤ 1 / √(max y M₁) := by positivity
  linarith

theorem sparsificationPotential_step {B M₁ c a : ℝ} (hM : 0 < M₁)
    (hc : 128 / 127 * M₁ < c) (hB : a * √c ≤ B * (√(128 / 127) - 1)) :
    sparsificationPotential B M₁ (127 / 128 * c) + a ≤ sparsificationPotential B M₁ c := by
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have h1 : M₁ ≤ 127 / 128 * c := by linarith
  have h2 : M₁ ≤ c := by linarith
  unfold sparsificationPotential
  rw [max_eq_left h1, max_eq_left h2]
  have hs : √(127 / 128 * c) = √(127 / 128) * √c := Real.sqrt_mul (by norm_num) c
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc0
  have hq : √(128 / 127) * √(127 / 128) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hq0 : 0 < √(127 / 128 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have e : 1 / √(127 / 128 * c) = √(128 / 127) / √c := by
    rw [hs, div_eq_div_iff (by positivity) hsc.ne']
    rw [one_mul, ← mul_assoc, hq, one_mul]
  rw [e]
  have e2 : a ≤ B * (√(128 / 127) - 1) / √c := by
    rw [le_div_iff₀ hsc]; exact hB
  have e3 : B * (1 / √M₁ - √(128 / 127) / √c) + B * (√(128 / 127) - 1) / √c =
      B * (1 / √M₁ - 1 / √c) := by
    field_simp
    ring
  linarith

end B0088
