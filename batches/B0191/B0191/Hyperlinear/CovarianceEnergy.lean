module

public import B0191.Hyperlinear.CovarianceMass

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {d : ℕ} {c : ℝ}

theorem covariance_energy_eq (hc : 0 < c) (X : ι → ComplexMatrix d)
    (C : ComplexMatrix (d * d)) :
    (C * (1 + c • familyCovariance X) * star C).trace.re / (c * d) =
      Spectral.hilbertSchmidtSq C / (c * d) + ‖familyVector (applyToFamily C X)‖ ^ 2 := by
  rw [← familyCovariance_trace, familyCovariance_applyToFamily, mul_add, mul_one, add_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul,
    Complex.add_re, Complex.re_ofReal_mul, add_div, mul_div_mul_left _ _ hc.ne',
    Spectral.hilbertSchmidtSq_eq_trace, Matrix.trace_mul_comm C, Matrix.star_eq_conjTranspose]

theorem covariance_difference_eq (hc : 0 < c) (X : ι → ComplexMatrix d)
    (Y : κ → ComplexMatrix d) :
    let R := resolvent (c • familyCovariance X)
    ((1 - R * R) * (c • familyCovariance X - c • familyCovariance Y)).trace.re / (c * d) =
      familyFunctional R Y - familyFunctional R X +
        2 * (‖familyVector X‖ ^ 2 - ‖familyVector Y‖ ^ 2) := by
  let R := resolvent (c • familyCovariance X)
  have he : star R = R :=
    (resolvent_posDef ((familyCovariance_posSemidef X).smul hc.le)).isHermitian
  have ht (A : ComplexMatrix (d * d)) : (R * A * star R).trace = (R * R * A).trace := by
    rw [Matrix.trace_mul_comm, he, ← mul_assoc]
  dsimp only
  rw [← smul_sub, mul_smul_comm, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    mul_div_mul_left _ _ hc.ne', sub_mul, one_mul, mul_sub, familyFunctional_eq,
    familyFunctional_eq, ← familyCovariance_trace, ← familyCovariance_trace]
  unfold R at ht
  simp only [Matrix.trace_sub, Complex.sub_re, ht]
  ring

theorem covariance_energy_bound (hd : 0 < d) (hc : 0 < c)
    (L : J → ComplexMatrix (d * d))
    (hq : (1 - ∑ j, star (L j) * L j).PosSemidef)
    (hp : (1 - ∑ j, L j * star (L j)).PosSemidef)
    {X : ι → ComplexMatrix d} {Y : κ → ComplexMatrix d}
    (hy : familyCovariance Y = ∑ j, L j * familyCovariance X * star (L j)) :
    let A := c • familyCovariance X
    let C := fun j => resolventCommutator A (L j)
    (∑ j, (Spectral.hilbertSchmidtSq (C j) / (c * d) +
        ‖familyVector (applyToFamily (C j) X)‖ ^ 2)) ≤
      familyFunctional (resolvent A) Y - familyFunctional (resolvent A) X +
        2 * (‖familyVector X‖ ^ 2 - ‖familyVector Y‖ ^ 2) := by
  have hh := resolvent_trace_bound ((familyCovariance_posSemidef X).smul hc.le) L hq hp
  dsimp only [normalizedTrace] at hh
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)] at hh
  have ht := div_le_div_of_nonneg_right hh (show 0 ≤ c * d by positivity)
  have he : ∑ j, L j * (c • familyCovariance X) * star (L j) = c • familyCovariance Y := by
    simp only [hy, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  rw [he, covariance_difference_eq hc X Y, Finset.sum_div] at ht
  simp only [covariance_energy_eq hc X] at ht
  exact ht

end

end B0191
