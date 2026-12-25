module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dotProduct_diagonal_mulVec (z v : ι → ℝ) :
    v ⬝ᵥ (diagonal z *ᵥ v) = ∑ k, z k * v k ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem posDef_diagonal_sub {z : ι → ℝ} (hz : ∀ k, 0 < z k) {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (hBz : ∀ v : ι → ℝ, 2 * (v ⬝ᵥ (B *ᵥ v)) ≤ ∑ k, z k * v k ^ 2) :
    (diagonal z - B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [isHermitian_iff_isSymm]
    exact (isSymm_diagonal z).sub hB
  · simp only [star_trivial]
    rw [sub_mulVec, dotProduct_sub, dotProduct_diagonal_mulVec]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    have hk2 : 0 < v k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
    have h2 : 0 < ∑ l, z l * v l ^ 2 :=
      Finset.sum_pos' (fun l _ => mul_nonneg (hz l).le (sq_nonneg _))
        ⟨k, mem_univ k, mul_pos (hz k) hk2⟩
    linarith [hBz v]

theorem dotProduct_inv_mulVec_le {z : ι → ℝ} (hz : ∀ k, 0 < z k) {B : Matrix ι ι ℝ}
    (hBz : ∀ v : ι → ℝ, 2 * (v ⬝ᵥ (B *ᵥ v)) ≤ ∑ k, z k * v k ^ 2) {Y : Matrix ι ι ℝ}
    (hDY : (diagonal z - B) * Y = 1) (u : ι → ℝ) :
    u ⬝ᵥ (Y *ᵥ u) ≤ 2 * ∑ k, u k ^ 2 / z k := by
  set v := Y *ᵥ u with hv
  have hu : (diagonal z - B) *ᵥ v = u := by
    rw [hv, mulVec_mulVec, hDY, one_mulVec]
  have hs : u ⬝ᵥ v = v ⬝ᵥ (diagonal z *ᵥ v) - v ⬝ᵥ (B *ᵥ v) := by
    rw [← hu, dotProduct_comm, sub_mulVec, dotProduct_sub]
  rw [dotProduct_diagonal_mulVec] at hs
  have hterm : ∀ k, u k * v k ≤ z k * v k ^ 2 / 4 + u k ^ 2 / z k := by
    intro k
    have hzk := hz k
    rw [div_add_div _ _ (by norm_num : (4 : ℝ) ≠ 0) hzk.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z k * v k - 2 * u k)]
  have hsum : u ⬝ᵥ v ≤ (∑ k, z k * v k ^ 2) / 4 + ∑ k, u k ^ 2 / z k := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    show ∑ k, u k * v k ≤ _
    exact Finset.sum_le_sum fun k _ => hterm k
  linarith [hBz v]

theorem trace_inv_diagonal_sub_le {z : ι → ℝ} (hz : ∀ k, 0 < z k) {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (hBz : ∀ v : ι → ℝ, 2 * (v ⬝ᵥ (B *ᵥ v)) ≤ ∑ k, z k * v k ^ 2) :
    trace ((diagonal z - B)⁻¹) ≤ ∑ k, 1 / z k + ∑ k, B k k / z k ^ 2 +
      2 * ∑ k, ∑ l, B k l ^ 2 / (z k ^ 2 * z l) := by
  have hD := posDef_diagonal_sub hz hB hBz
  have hDu : IsUnit (diagonal z - B).det := (isUnit_iff_isUnit_det _).mp hD.isUnit
  set Y := (diagonal z - B)⁻¹ with hY
  have hDY : (diagonal z - B) * Y = 1 := mul_nonsing_inv _ hDu
  have hYD : Y * (diagonal z - B) = 1 := nonsing_inv_mul _ hDu
  set G : Matrix ι ι ℝ := diagonal fun k => 1 / z k with hG
  have hGZ : G * diagonal z = 1 := by
    rw [hG, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    field_simp [(hz k).ne']
  have hZG : diagonal z * G = 1 := by
    rw [hG, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    field_simp [(hz k).ne']
  have e1 : Y = G + G * B * Y := by
    have h : G * (diagonal z - B) * Y = G := by rw [Matrix.mul_assoc, hDY, Matrix.mul_one]
    rw [Matrix.mul_sub, hGZ, Matrix.sub_mul, Matrix.one_mul] at h
    calc Y = (Y - G * B * Y) + G * B * Y := by abel
      _ = G + G * B * Y := by rw [h]
  have e2 : Y = G + Y * B * G := by
    have h : Y * ((diagonal z - B) * G) = G := by
      rw [← Matrix.mul_assoc, hYD, Matrix.one_mul]
    rw [Matrix.sub_mul, hZG, Matrix.mul_sub, Matrix.mul_one] at h
    calc Y = (Y - Y * (B * G)) + Y * B * G := by rw [Matrix.mul_assoc]; abel
      _ = G + Y * B * G := by rw [h]
  have e3 : G * B * Y = G * B * G + G * B * Y * B * G := by
    conv_lhs => rw [e2]
    rw [Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  have e4 : Y = G + G * B * G + G * B * Y * B * G := by
    rw [add_assoc, ← e3]
    exact e1
  have hdiag : ∀ k, Y k k = 1 / z k + B k k / z k ^ 2 +
      (1 / z k) ^ 2 * ∑ l, B k l * ∑ m, Y l m * B k m := by
    intro k
    have h := congrFun (congrFun e4 k) k
    have e6 : G * B * Y * B * G = G * (B * Y * B) * G := by simp only [Matrix.mul_assoc]
    rw [e6] at h
    rw [h, Matrix.add_apply, Matrix.add_apply, hG, mul_diagonal, diagonal_mul, mul_diagonal,
      diagonal_mul, diagonal_apply_eq]
    have e7 : (B * Y * B) k k = ∑ l, B k l * ∑ m, Y l m * B k m := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hB.apply k m]
      ring
    rw [e7]
    ring
  have hquad : ∀ k, ∑ l, B k l * ∑ m, Y l m * B k m ≤ 2 * ∑ l, B k l ^ 2 / z l := by
    intro k
    have h := dotProduct_inv_mulVec_le hz hBz hDY (fun l => B k l)
    simpa [dotProduct, mulVec] using h
  rw [Matrix.trace]
  simp only [Matrix.diag]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hdiag k]
  have hk : 0 ≤ (1 / z k) ^ 2 := sq_nonneg _
  have e5 : 2 * ∑ l, B k l ^ 2 / (z k ^ 2 * z l) = (1 / z k) ^ 2 * (2 * ∑ l, B k l ^ 2 / z l) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e5]
  linarith [mul_le_mul_of_nonneg_left (hquad k) hk]

end

end B0118
