module

public import B0191.Hyperlinear.FamilyAdjoint

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι : Type} {d : ℕ}

def applyToFamily (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    ι → ComplexMatrix d := columnFamily (R * familyColumns X)

theorem applyToFamily_sub (R : ComplexMatrix (d * d)) (X Y : ι → ComplexMatrix d) :
    applyToFamily R (X - Y) = applyToFamily R X - applyToFamily R Y := by
  have he : familyColumns (X - Y) = familyColumns X - familyColumns Y := rfl
  rw [applyToFamily, he, Matrix.mul_sub]
  rfl

variable [Fintype ι]

theorem familyCovariance_applyToFamily (R : ComplexMatrix (d * d))
    (X : ι → ComplexMatrix d) :
    familyCovariance (applyToFamily R X) = R * familyCovariance X * star R := by
  rw [familyCovariance, applyToFamily, familyColumns_columnFamily, Matrix.conjTranspose_mul,
    familyCovariance, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem familyVector_hilbertSchmidtSq (X : ι → ComplexMatrix d) :
    ‖familyVector X‖ ^ 2 = Spectral.hilbertSchmidtSq (familyColumns X) / d := by
  rw [← familyCovariance_trace, familyCovariance, Matrix.trace_mul_comm,
    Spectral.hilbertSchmidtSq_eq_trace]

theorem familyVector_applyToFamily_le {R : ComplexMatrix (d * d)}
    (hr : Spectral.IsContraction R) (X : ι → ComplexMatrix d) :
    ‖familyVector (applyToFamily R X)‖ ≤ ‖familyVector X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_hilbertSchmidtSq,
    familyVector_hilbertSchmidtSq, applyToFamily, familyColumns_columnFamily]
  exact div_le_div_of_nonneg_right (hr.hilbertSchmidtSq_mul_le _) (Nat.cast_nonneg _)

def familyFunctional (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) : ℝ :=
  ‖familyVector X‖ ^ 2 + ‖familyVector (applyToFamily R X)‖ ^ 2

theorem familyFunctional_eq (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    familyFunctional R X = ((familyCovariance X).trace.re +
      (R * familyCovariance X * star R).trace.re) / d := by
  rw [familyFunctional, ← familyCovariance_trace, ← familyCovariance_trace,
    familyCovariance_applyToFamily, add_div]

theorem norm_sq_difference_le {E : Type*} [NormedAddCommGroup E]
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * ‖x - y‖ := by
  have hh : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le _ _
  have ht := mul_le_mul hh (show ‖x‖ + ‖y‖ ≤ 2 by linarith)
    (by positivity) (norm_nonneg _)
  linarith only [ht]

theorem familyFunctional_le {R : ComplexMatrix (d * d)} (hr : Spectral.IsContraction R)
    {X Y : ι → ComplexMatrix d} (hd : 0 < d)
    (hx : IsContractiveFamily X) (hy : IsContractiveFamily Y) :
    familyFunctional R X ≤ familyFunctional R Y + 4 * ‖familyVector X - familyVector Y‖ := by
  have ht := familyVector_applyToFamily_le hr (X - Y)
  rw [applyToFamily_sub, map_sub, map_sub] at ht
  have hh := norm_sq_difference_le ((familyVector_applyToFamily_le hr X).trans (hx.norm_le hd))
    ((familyVector_applyToFamily_le hr Y).trans (hy.norm_le hd))
  unfold familyFunctional
  linarith only [hh, ht, norm_sq_difference_le (hx.norm_le hd) (hy.norm_le hd)]

theorem IsMaximizingCovariance.familyFunctional_le {G κ : Type} [Fintype κ]
    {S : Finset G} {U : G → UnitaryMatrix d} {c ε : ℝ} {X : ι → ComplexMatrix d}
    {Y : κ → ComplexMatrix d} (h : IsMaximizingCovariance S U ε c (familyCovariance X))
    (hc : 0 < c) (hd : 0 < d) (hy : covarianceBounds S U ε (familyCovariance Y)) :
    let R := resolvent (c • familyCovariance X)
    familyFunctional R Y ≤ familyFunctional R X := by
  dsimp only
  rw [familyFunctional_eq, familyFunctional_eq]
  exact div_le_div_of_nonneg_right (h.trace_bound hc hy hd) (Nat.cast_nonneg _)

end

end B0191
