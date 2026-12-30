module

public import B0191.Hyperlinear.CommutatorVariation

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d}

theorem resolventCommutator_update (ha : A.PosSemidef) (hf : f.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (u : ComplexMatrix d) :
    let R := resolvent A
    let Y := resolventCommutator (A + c • f) u
    resolventCommutator A u + c • (R * (u * f - f * u) * R) =
      (1 + c • (R * f)) * Y * (1 + c • (f * R)) := by
  let R := resolvent A
  let B := 1 + (A + c • f)
  let Y := resolventCommutator (A + c • f) u
  have he : 1 + c • (R * f) = R * B := by
    unfold B R
    rw [← add_assoc, mul_add, resolvent_mul ha, mul_smul_comm]
  have he' : 1 + c • (f * R) = B * R := by
    unfold B R
    rw [← add_assoc, add_mul, mul_resolvent ha, smul_mul_assoc]
  have hh : R * (u * A - A * u) * R = resolventCommutator A u := by
    rw [← resolventCommutator_eq ha, ← mul_assoc, ← mul_assoc, show R * (1 + A) = 1 from
      resolvent_mul ha, one_mul, mul_assoc, show (1 + A) * R = 1 from mul_resolvent ha, mul_one]
  have ht : B * Y * B = (u * A - A * u) + c • (u * f - f * u) := by
    rw [show B * Y * B = _ from resolventCommutator_eq (ha.add (hf.smul hc)) u,
      mul_add, add_mul, add_sub_add_comm, smul_mul_assoc, mul_smul_comm, smul_sub]
  dsimp only
  rw [he, he', mul_assoc R B, ← mul_assoc _ B R, mul_assoc R (B * Y), ht,
    mul_add, add_mul, hh, mul_smul_comm, smul_mul_assoc]

theorem matrixVector_real_smul (t : ℝ) (X : ComplexMatrix d) :
    ‖matrixVector (t • X)‖ = |t| * ‖matrixVector X‖ := by
  have he : matrixVector (t • X) = t • matrixVector X := by
    rw [matrixVector, matrixVector, smul_comm]
    rfl
  rw [he, norm_smul, Real.norm_eq_abs]

theorem matrixVector_mul_le {R : ComplexMatrix d} (hr : Spectral.IsContraction R)
    (x : ComplexMatrix d) :
    ‖matrixVector (R * x)‖ ≤ ‖matrixVector x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (matrixVector_contraction hr _)

theorem matrixVector_mul_le_right {R : ComplexMatrix d} (hh : star R = R)
    (hr : Spectral.IsContraction R) (x : ComplexMatrix d) :
    ‖matrixVector (x * R)‖ ≤ ‖matrixVector x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (matrixVector_contraction_right hh hr _)

theorem matrixVector_update_left {R : ComplexMatrix d} (hr : Spectral.IsContraction R)
    (hf : Spectral.IsContraction f) {c : ℝ} (hc : 0 ≤ c) (x : ComplexMatrix d) :
    ‖matrixVector ((1 + c • (R * f)) * x)‖ ≤ (1 + c) * ‖matrixVector x‖ := by
  rw [add_mul, one_mul, smul_mul_assoc, mul_assoc, matrixVector_add, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [matrixVector_real_smul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((matrixVector_mul_le hr _).trans
    (matrixVector_mul_le hf _)) hc

theorem matrixVector_update_right {R : ComplexMatrix d} (hh : star R = R)
    (hr : Spectral.IsContraction R) (hf : star f = f) (hf' : f * f = f)
    {c : ℝ} (hc : 0 ≤ c) (x : ComplexMatrix d) :
    ‖matrixVector (x * (1 + c • (f * R)) * f)‖ ≤ (1 + c) * ‖matrixVector (x * f)‖ := by
  have hp := projection_contraction hf hf'
  rw [mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc x f R, matrixVector_add, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [matrixVector_real_smul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((matrixVector_mul_le_right hf hp _).trans
    (matrixVector_mul_le_right hh hr _)) hc

end

end B0191
