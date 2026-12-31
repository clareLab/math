module

public import B0197.Embedding.Tests
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem sum_zpow_two_le (S : Finset ℤ) (j₀ : ℤ) (h : ∀ j ∈ S, j ≤ j₀) :
    ∑ j ∈ S, (2 : ℝ) ^ j ≤ 2 * 2 ^ j₀ := by
  have e : ∀ j ∈ S, (2 : ℝ) ^ j = 2 ^ j₀ * (1 / 2 : ℝ) ^ (j₀ - j).toNat := by
    intro j hj
    have h1 : (((j₀ - j).toNat : ℕ) : ℤ) = j₀ - j := Int.toNat_of_nonneg (by linarith [h j hj])
    rw [one_div, inv_pow, ← zpow_natCast, h1, ← zpow_neg, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_image (g := fun j => (j₀ - j).toNat) (f := fun n => (1 / 2 : ℝ) ^ n)
    fun a ha b hb hab => by
      have h1 := h a ha
      have h2 := h b hb
      simp only at hab
      omega]
  exact (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans_eq
    tsum_geometric_two

theorem inv_scale (j : ℤ) : (scale j)⁻¹ = (2 : ℝ) ^ j := by
  rw [scale, zpow_neg, inv_inv]

theorem sum_inv_scale_le (J : Finset ℤ) {a : ℝ} (ha : 0 < a) :
    ∑ j ∈ J with a < scale j, (scale j)⁻¹ ≤ 2 / a := by
  set S := J.filter fun j => a < scale j
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    positivity
  set j₀ := S.max' hS
  have hj₀ : a < scale j₀ := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have h1 : ∑ j ∈ S, (scale j)⁻¹ ≤ 2 * 2 ^ j₀ := by
    simp only [inv_scale]
    exact sum_zpow_two_le S j₀ fun j hj => S.le_max' j hj
  have h2 : (2 : ℝ) ^ j₀ ≤ 1 / a := by
    rw [← inv_scale, le_div_iff₀ ha]
    have := scale_pos j₀
    rw [inv_mul_le_iff₀ this, mul_one]
    exact hj₀.le
  calc ∑ j ∈ S, (scale j)⁻¹ ≤ 2 * 2 ^ j₀ := h1
    _ ≤ 2 * (1 / a) := by linarith
    _ = 2 / a := by ring

theorem heisDist_one_dilation (hk : 0 < k) {r : ℝ} (hr : 0 < r) (x y : Heis k) :
    heisDist 1 (dilation r⁻¹ (x⁻¹ * y)) = r⁻¹ * heisDist x y := by
  rw [← dilation_one r⁻¹, heisDist_dilation hk (inv_pos.2 hr), ← heisDist_eq_one_left]

theorem heisDist_dilation_inv_mul (hk : 0 < k) {r : ℝ} (hr : 0 < r) (x y y' : Heis k) :
    heisDist (dilation r⁻¹ (x⁻¹ * y)) (dilation r⁻¹ (x⁻¹ * y')) = r⁻¹ * heisDist y y' := by
  rw [heisDist_dilation hk (inv_pos.2 hr), heisDist_mul_left]

theorem abs_sum_dyadic_le (hk : 0 < k) {f : Heis k → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hf1 : f 1 = 0)
    (hL : ∀ u u', |f u' - f u| ≤ L * heisDist u u')
    (hsupp : ∀ u, 1 / 4 ≤ heisDist 1 u → f u = 0) (J : Finset ℤ) (x y : Heis k) :
    |∑ j ∈ J, f (dilation (scale j)⁻¹ (x⁻¹ * y))| ≤ L / 2 := by
  set d := heisDist x y
  rcases (heisDist_nonneg x y).eq_or_lt with hd | hd
  · have hxy : x = y := eq_of_heisDist_eq_zero hk hd.symm
    rw [hxy, inv_mul_cancel]
    simp only [dilation_one, hf1, Finset.sum_const_zero, abs_zero]
    linarith
  have hpt : ∀ j ∈ J, |f (dilation (scale j)⁻¹ (x⁻¹ * y))| ≤
      if 4 * d < scale j then L * d * (scale j)⁻¹ else 0 := by
    intro j _
    have hr := scale_pos j
    have hD := heisDist_one_dilation hk hr x y
    split_ifs with hj
    · have h := hL 1 (dilation (scale j)⁻¹ (x⁻¹ * y))
      rw [hf1, sub_zero, hD] at h
      exact h.trans_eq (by ring)
    · rw [hsupp _ (by
        rw [hD, le_inv_mul_iff₀ hr]
        linarith), abs_zero]
  calc |∑ j ∈ J, f (dilation (scale j)⁻¹ (x⁻¹ * y))| ≤
        ∑ j ∈ J, |f (dilation (scale j)⁻¹ (x⁻¹ * y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, if 4 * d < scale j then L * d * (scale j)⁻¹ else 0 := Finset.sum_le_sum hpt
    _ = L * d * ∑ j ∈ J with 4 * d < scale j, (scale j)⁻¹ := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ ≤ L * d * (2 / (4 * d)) :=
        mul_le_mul_of_nonneg_left (sum_inv_scale_le J (by positivity)) (by positivity)
    _ = L / 2 := by
        have hd0 : d ≠ 0 := ne_of_gt hd
        field_simp
        ring

theorem abs_sum_dyadic_sub_le (hk : 0 < k) {f : Heis k → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ u u', |f u' - f u| ≤ L * heisDist u u')
    (hsupp : ∀ u, 1 / 4 ≤ heisDist 1 u → f u = 0) (J : Finset ℤ) {x y y' : Heis k} {r : ℝ}
    (hr : 0 < r) (hy : r ≤ heisDist x y) (hy' : r ≤ heisDist x y') :
    |∑ j ∈ J, f (dilation (scale j)⁻¹ (x⁻¹ * y)) -
      ∑ j ∈ J, f (dilation (scale j)⁻¹ (x⁻¹ * y'))| ≤ L * heisDist y y' / (2 * r) := by
  set d := heisDist y y'
  have hd := heisDist_nonneg y y'
  have hpt : ∀ j ∈ J, |f (dilation (scale j)⁻¹ (x⁻¹ * y)) - f (dilation (scale j)⁻¹ (x⁻¹ * y'))| ≤
      if 4 * r < scale j then L * d * (scale j)⁻¹ else 0 := by
    intro j _
    have hs := scale_pos j
    split_ifs with hj
    · have h := hL (dilation (scale j)⁻¹ (x⁻¹ * y')) (dilation (scale j)⁻¹ (x⁻¹ * y))
      rw [heisDist_dilation_inv_mul hk hs, heisDist_comm y' y] at h
      exact h.trans_eq (by ring)
    · have hsc : scale j ≤ 4 * r := le_of_not_gt hj
      have e1 : ∀ z, r ≤ heisDist x z → f (dilation (scale j)⁻¹ (x⁻¹ * z)) = 0 := fun z hz =>
        hsupp _ (by
          rw [heisDist_one_dilation hk hs, le_inv_mul_iff₀ hs]
          linarith)
      rw [e1 y hy, e1 y' hy', sub_zero, abs_zero]
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ J, (f (dilation (scale j)⁻¹ (x⁻¹ * y)) - f (dilation (scale j)⁻¹ (x⁻¹ * y')))| ≤
        ∑ j ∈ J, |f (dilation (scale j)⁻¹ (x⁻¹ * y)) - f (dilation (scale j)⁻¹ (x⁻¹ * y'))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, if 4 * r < scale j then L * d * (scale j)⁻¹ else 0 := Finset.sum_le_sum hpt
    _ = L * d * ∑ j ∈ J with 4 * r < scale j, (scale j)⁻¹ := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ ≤ L * d * (2 / (4 * r)) :=
        mul_le_mul_of_nonneg_left (sum_inv_scale_le J (by positivity)) (by positivity)
    _ = L * d / (2 * r) := by
        field_simp
        ring

end

end B0197
