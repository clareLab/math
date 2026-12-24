module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0088

open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_inner_real_smul_right (x y : H) (r : ℝ) :
    RCLike.re ⟪x, r • y⟫_ℂ = r * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, RCLike.re_ofReal_mul]

theorem inner_map_left_eq (U : H ≃ₗᵢ[ℂ] H) (x y : H) : ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ := by
  conv_lhs => rw [← U.apply_symm_apply y]
  rw [LinearIsometryEquiv.inner_map_map]

noncomputable def lazyAverage (U : H ≃ₗᵢ[ℂ] H) (q : ℝ) (x : H) : H :=
  x - q • (x - (2 : ℝ)⁻¹ • (U x + U.symm x))

theorem re_inner_sub_lazyAverage (U : H ≃ₗᵢ[ℂ] H) (q : ℝ) (x y : H) :
    RCLike.re ⟪x, y - lazyAverage U q y⟫_ℂ = q / 2 * RCLike.re ⟪U x - x, U y - y⟫_ℂ := by
  simp only [lazyAverage, inner_sub_left, inner_sub_right, inner_add_right, map_sub, map_add,
    re_inner_real_smul_right, inner_map_left_eq U, LinearIsometryEquiv.symm_apply_apply]
  ring

theorem norm_sq_lazyAverage_le (U : H ≃ₗᵢ[ℂ] H) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (x : H) : q / 2 * ‖U x - x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖lazyAverage U q x‖ ^ 2 := by
  set w : H := x - (2 : ℝ)⁻¹ • (U x + U.symm x) with hw
  have hw' : w = -((2 : ℝ)⁻¹ • ((U x - x) + (U.symm x - x))) := by
    rw [hw]
    module
  have hsymm : ‖U.symm x - x‖ = ‖U x - x‖ := by
    rw [← U.norm_map (U.symm x - x), map_sub, U.apply_symm_apply, norm_sub_rev]
  have hwn : ‖w‖ ≤ ‖U x - x‖ := by
    rw [hw', norm_neg, norm_smul]
    have := norm_add_le (U x - x) (U.symm x - x)
    rw [hsymm] at this
    have h2 : ‖(2 : ℝ)⁻¹‖ = 2⁻¹ := by norm_num
    rw [h2]
    linarith
  have hxw : RCLike.re ⟪x, w⟫_ℂ = ‖U x - x‖ ^ 2 / 2 := by
    have h1 : RCLike.re ⟪x, U.symm x⟫_ℂ = RCLike.re ⟪x, U x⟫_ℂ := by
      rw [← inner_map_left_eq, inner_re_symm]
    have h2 : ‖U x - x‖ ^ 2 = 2 * ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, U x⟫_ℂ := by
      rw [norm_sub_sq (𝕜 := ℂ), U.norm_map, inner_re_symm]
      ring
    rw [hw, inner_sub_right, map_sub, re_inner_real_smul_right, inner_add_right, map_add, h1,
      inner_self_eq_norm_sq, h2]
    ring
  have hA : lazyAverage U q x = x - q • w := rfl
  have hnorm : ‖lazyAverage U q x‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (q * RCLike.re ⟪x, w⟫_ℂ) + q ^ 2 * ‖w‖ ^ 2 := by
    rw [hA, norm_sub_sq (𝕜 := ℂ), re_inner_real_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hq0]
    ring
  rw [hnorm, hxw]
  have h3 : ‖w‖ ^ 2 ≤ ‖U x - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
  have h4 : q ^ 2 * ‖w‖ ^ 2 ≤ q ^ 2 * ‖U x - x‖ ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
  have h5 : 0 ≤ ‖U x - x‖ ^ 2 := sq_nonneg _
  have h6 : q ^ 2 * ‖U x - x‖ ^ 2 ≤ q / 2 * ‖U x - x‖ ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hq0 h5) (by linarith : (0 : ℝ) ≤ 1 / 2 - q)]
  linarith

noncomputable def lazyProduct : (n : ℕ) → (Fin n → H ≃ₗᵢ[ℂ] H) → (Fin n → ℝ) → H → H
  | 0, _, _, v => v
  | n + 1, U, q, v =>
    lazyAverage (U 0) (q 0) (lazyProduct n (fun j => U j.succ) (fun j => q j.succ) v)

theorem lazyProduct_zero (U : Fin 0 → H ≃ₗᵢ[ℂ] H) (q : Fin 0 → ℝ) (v : H) :
    lazyProduct 0 U q v = v :=
  rfl

theorem lazyProduct_succ {n : ℕ} (U : Fin (n + 1) → H ≃ₗᵢ[ℂ] H) (q : Fin (n + 1) → ℝ) (v : H) :
    lazyProduct (n + 1) U q v =
      lazyAverage (U 0) (q 0) (lazyProduct n (fun j => U j.succ) (fun j => q j.succ) v) :=
  rfl

theorem re_inner_sub_lazyProduct_le_aux : ∀ (n : ℕ) (U : Fin n → H ≃ₗᵢ[ℂ] H) (q : Fin n → ℝ),
    (∀ j, 0 ≤ q j ∧ q j ≤ 1 / 2) → ∀ v : H,
    RCLike.re ⟪v, v - lazyProduct n U q v⟫_ℂ ≤
      ∑ j, q j / 2 * ‖U j v - v‖ ^ 2 + (‖v‖ ^ 2 - ‖lazyProduct n U q v‖ ^ 2) / 4
  | 0, U, q, _, v => by simp [lazyProduct_zero]
  | n + 1, U, q, hq, v => by
    have ih := re_inner_sub_lazyProduct_le_aux n (fun j => U j.succ) (fun j => q j.succ)
      (fun j => hq j.succ) v
    beta_reduce at ih
    set u := lazyProduct n (fun j => U j.succ) (fun j => q j.succ) v with hu
    rw [lazyProduct_succ, ← hu, Fin.sum_univ_succ]
    have e1 : v - lazyAverage (U 0) (q 0) u = (v - u) + (u - lazyAverage (U 0) (q 0) u) := by
      abel
    rw [e1, inner_add_right, map_add, re_inner_sub_lazyAverage]
    have h2 := norm_sq_lazyAverage_le (U 0) (hq 0).1 (hq 0).2 u
    have h3 : RCLike.re ⟪U 0 v - v, U 0 u - u⟫_ℂ ≤
        ‖U 0 v - v‖ ^ 2 + ‖U 0 u - u‖ ^ 2 / 4 := by
      have := re_inner_le_norm (𝕜 := ℂ) (U 0 v - v) (U 0 u - u)
      nlinarith [sq_nonneg (‖U 0 v - v‖ - ‖U 0 u - u‖ / 2)]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ q 0 / 2 by linarith [(hq 0).1])
    linarith

theorem re_inner_sub_lazyProduct_le {n : ℕ} (U : Fin n → H ≃ₗᵢ[ℂ] H) (q : Fin n → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1 / 2) (v : H) :
    RCLike.re ⟪v, v - lazyProduct n U q v⟫_ℂ ≤ ∑ j, q j * ‖U j v - v‖ ^ 2 := by
  have h := re_inner_sub_lazyProduct_le_aux n U q hq v
  have h2 : ‖v‖ ^ 2 - ‖lazyProduct n U q v‖ ^ 2 ≤
      2 * RCLike.re ⟪v, v - lazyProduct n U q v⟫_ℂ := by
    have := norm_sub_sq (𝕜 := ℂ) v (lazyProduct n U q v)
    rw [inner_sub_right, map_sub, inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v - lazyProduct n U q v‖]
  have h3 : ∑ j, q j / 2 * ‖U j v - v‖ ^ 2 = (∑ j, q j * ‖U j v - v‖ ^ 2) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [h3] at h
  linarith

end B0088
