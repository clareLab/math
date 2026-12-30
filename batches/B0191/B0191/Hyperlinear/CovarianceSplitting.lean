module

public import B0191.Hyperlinear.ScalarMultiplier

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {m d : ℕ} {D : ComplexMatrix m} {c : ℝ}

theorem resolvent_covariance_split (hd : D.PosSemidef) (hc : 0 < c) :
    let R := resolvent (c • D)
    let B := 1 - R
    let F := R + R - 1
    D = (4 / c) • (B * star B) + F * D * star F := by
  let R := resolvent (c • D)
  have hr : star R = R := (resolvent_posDef (hd.smul hc.le)).isHermitian
  have he : c⁻¹ • (1 - R) = R * D := by
    rw [← resolvent_mul_self (hd.smul hc.le), mul_smul_comm, inv_smul_smul₀ hc.ne']
  have hh : D * R = R * D := by
    rw [← he, ← self_mul_resolvent (hd.smul hc.le), smul_mul_assoc, inv_smul_smul₀ hc.ne']
  have hf (Z : ComplexMatrix m) : (4 : ℝ) • Z = Z + Z + (Z + Z) := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul]
  change D = (4 / c) • ((1 - R) * star (1 - R)) + (R + R - 1) * D * star (R + R - 1)
  rw [star_sub, star_sub, star_add, star_one, hr, div_eq_mul_inv, ← smul_smul,
    ← smul_mul_assoc, he, hf]
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, hh]
  abel

theorem covariance_split_trace (hd : D.PosSemidef) (hc : 0 < c) (T : ComplexMatrix m) :
    let R := resolvent (c • D)
    let F := R + R - 1
    (T * D * star T).trace.re = 4 / c * Spectral.hilbertSchmidtSq (T * (1 - R)) +
      (T * (F * D * star F) * star T).trace.re := by
  let R := resolvent (c • D)
  let B := 1 - R
  have he : T * (B * star B) * star T = T * B * star (T * B) := by
    simp only [star_mul, mul_assoc]
  dsimp only
  conv_lhs => rw [resolvent_covariance_split hd hc]
  rw [mul_add T, add_mul, mul_smul_comm, smul_mul_assoc, he, Matrix.trace_add,
    Complex.add_re, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Spectral.hilbertSchmidtSq_eq_trace, Matrix.trace_mul_comm (T * B),
    Matrix.star_eq_conjTranspose]

variable {ι : Type} [Fintype ι]

theorem family_norm_split (X : ι → ComplexMatrix d) (hc : 0 < c)
    (T : ComplexMatrix (d * d)) :
    let R := resolvent (c • familyCovariance X)
    let F := R + R - 1
    ‖familyVector (applyToFamily T X)‖ ^ 2 =
      4 * (Spectral.hilbertSchmidtSq (T * (1 - R)) / (c * d)) +
        ‖familyVector (applyToFamily T (applyToFamily F X))‖ ^ 2 := by
  dsimp only
  rw [← familyCovariance_trace, ← familyCovariance_trace, familyCovariance_applyToFamily,
    familyCovariance_applyToFamily T (applyToFamily _ X), familyCovariance_applyToFamily,
    covariance_split_trace (familyCovariance_posSemidef X) hc T, add_div]
  congr 1
  ring

end

end B0191
