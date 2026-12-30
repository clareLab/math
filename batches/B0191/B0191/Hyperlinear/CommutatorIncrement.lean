module

public import B0191.Hyperlinear.ResolventUpdate

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d}

theorem resolventCommutator_norm (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 0 ≤ c) (u : ComplexMatrix d) :
    ‖matrixVector (resolventCommutator A u * f)‖ ≤
      (1 + c) ^ 2 * ‖matrixVector (resolventCommutator (A + c • f) u * f)‖ +
      c * ‖matrixVector (u * f - f * u)‖ := by
  let R := resolvent A
  let Y := resolventCommutator (A + c • f) u
  have hh : star R = R := (resolvent_posDef ha).isHermitian
  have hr : Spectral.IsContraction R := resolvent_contraction ha
  have hp := projection_contraction hf hf'
  have hu := eq_sub_of_add_eq (resolventCommutator_update ha (projection_posSemidef hf hf') hc u)
  rw [hu, sub_mul, matrixVector_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · change ‖matrixVector ((1 + c • (R * f)) * Y * (1 + c • (f * R)) * f)‖ ≤ _
    rw [mul_assoc, mul_assoc (1 + c • (R * f)), ← mul_assoc Y, sq, mul_assoc (1 + c)]
    exact (matrixVector_update_left hr hp hc _).trans (mul_le_mul_of_nonneg_left
      (matrixVector_update_right hh hr hf hf' hc Y) (by positivity))
  · rw [smul_mul_assoc, matrixVector_real_smul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ((matrixVector_mul_le_right hf hp _).trans
      ((matrixVector_mul_le_right hh hr _).trans (matrixVector_mul_le hr _))) hc

theorem commutatorForm_increment (ha : A.PosSemidef) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 1 ≤ c) (u : ComplexMatrix d) :
    24 * commutatorForm (A + c • f) u + ‖matrixVector (resolventCommutator A u * f)‖ ^ 2 ≤
      24 * commutatorForm A u + 97 * c * ‖matrixVector (u * f - f * u)‖ ^ 2 := by
  let t : ℝ := 1 / 3
  have ht : 0 ≤ t := by norm_num [t]
  have hs : 0 ≤ c - t := by unfold t; linarith
  have hu := commutatorForm_step ha hf hf' ht u
  have hv := commutatorForm_step (ha.add ((projection_posSemidef hf hf').smul ht))
    hf hf' hs u
  rw [add_assoc, ← add_smul, add_sub_cancel] at hv
  let a := ‖matrixVector (resolventCommutator A u * f)‖
  let b := ‖matrixVector (resolventCommutator (A + t • f) u * f)‖
  let e := ‖matrixVector (u * f - f * u)‖
  have h₁ : a ^ 2 ≤ 4 * b ^ 2 + e ^ 2 := by
    have hh : a ≤ (1 + t) ^ 2 * b + t * e := resolventCommutator_norm ha hf hf' ht u
    have hb := pow_le_pow_left₀ (show 0 ≤ a from norm_nonneg _) hh 2
    change a ^ 2 ≤ ((1 + 1 / 3) ^ 2 * b + 1 / 3 * e) ^ 2 at hb
    linarith only [hb, sq_nonneg (e - 2 / 3 * b), sq_nonneg b]
  have h₂ : commutatorForm (A + c • f) u ≤
      commutatorForm (A + t • f) u + 4 * (c - t) * e ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hs (by norm_num)) (sq_nonneg _))).trans hv
  have h₃ : commutatorForm (A + t • f) u + (1 / 3) / 2 * b ^ 2 ≤
      commutatorForm A u + 4 * (1 / 3) * e ^ 2 := hu
  change _ + a ^ 2 ≤ _ + 97 * c * e ^ 2
  change commutatorForm (A + c • f) u ≤
    commutatorForm (A + t • f) u + 4 * (c - 1 / 3) * e ^ 2 at h₂
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hc (sq_nonneg e)]

end

end B0191
