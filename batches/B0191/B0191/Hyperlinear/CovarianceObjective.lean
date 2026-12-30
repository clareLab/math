module

public import B0191.Hyperlinear.CompactCovariances

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {m d : ℕ}

def covarianceObjective (c : ℝ) (D : ComplexMatrix m) : ℝ :=
  D.trace.re + (D * resolvent (c • D)).trace.re

theorem covarianceObjective_zero (D : ComplexMatrix m) :
    covarianceObjective 0 D = 2 * D.trace.re := by
  simp [covarianceObjective, resolvent, two_mul]

theorem continuousAt_resolvent {A : ComplexMatrix m} (ha : A.PosSemidef) :
    ContinuousAt resolvent A := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef ha).isUnit
  have hi : ContinuousAt Ring.inverse (1 + A).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd.ne_zero
  exact (continuousAt_matrix_inv _ hi).comp (continuousAt_const.add continuousAt_id)

theorem continuousAt_covarianceObjective {c : ℝ} (hc : 0 ≤ c)
    {D : ComplexMatrix m} (hd : D.PosSemidef) :
    ContinuousAt (fun p : ℝ × ComplexMatrix m => covarianceObjective p.1 p.2) (c, D) := by
  let f (p : ℝ × ComplexMatrix m) := p.1 • p.2
  have hf : ContinuousAt f (c, D) := (continuous_fst.smul continuous_snd).continuousAt
  have hr : ContinuousAt resolvent (f (c, D)) := continuousAt_resolvent (hd.smul hc)
  have hh : ContinuousAt (fun p : ℝ × ComplexMatrix m => resolvent (p.1 • p.2)) (c, D) :=
    hr.comp hf
  have ht : Continuous (fun X : ComplexMatrix m => X.trace.re) := by fun_prop
  exact (ht.continuousAt.comp continuous_snd.continuousAt).add
    (ht.continuousAt.comp (continuous_snd.continuousAt.mul hh))

theorem covarianceObjective_smul {c : ℝ} {D : ComplexMatrix m}
    (hc : 0 ≤ c) (hd : D.PosSemidef) :
    c * covarianceObjective c D = c * D.trace.re + (1 - resolvent (c • D)).trace.re := by
  rw [covarianceObjective, mul_add, ← self_mul_resolvent (hd.smul hc), smul_mul_assoc,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem covarianceObjective_upper {c : ℝ} {D : ComplexMatrix m}
    (hc : 0 ≤ c) (hd : D.PosSemidef) :
    c * covarianceObjective c D ≤ c * D.trace.re + m := by
  have ht := (Complex.nonneg_iff.mp (resolvent_posDef (hd.smul hc)).posSemidef.trace_nonneg).1
  rw [covarianceObjective_smul hc hd, Matrix.trace_sub, Complex.sub_re, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re]
  exact add_le_add_right (sub_le_self _ ht) _

theorem covarianceObjective_normalized {c : ℝ} {D : ComplexMatrix m}
    (hc : 0 ≤ c) (hd : D.PosSemidef) :
    resolventFunctional (c • D) = c * covarianceObjective c D / m := by
  rw [covarianceObjective_smul hc hd, add_div, resolventFunctional, normalizedTrace_smul,
    normalizedTrace, normalizedTrace, mul_div_assoc]

theorem identity_covariance_trace (hd : 0 < d) :
    (familyCovariance (fun _ : Unit => (1 : ComplexMatrix d))).trace.re = d := by
  have he := familyCovariance_trace (fun _ : Unit => (1 : ComplexMatrix d))
  rw [familyVector_sq, Fintype.sum_unique,
    show ‖matrixVector (1 : ComplexMatrix d)‖ = 1 from matrixVector_unitary_norm hd 1,
    one_pow, div_eq_iff (by exact_mod_cast hd.ne'), one_mul] at he
  exact he

end

end B0191
