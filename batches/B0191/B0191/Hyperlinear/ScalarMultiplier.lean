module

public import B0191.Hyperlinear.MatrixCommutant

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements Matrix

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem familyPairing_trace (X Y : ι → ComplexMatrix d) :
    (familyPairing Y X).trace = (familyColumns Y * (familyColumns X)ᴴ).trace := by
  rw [familyPairing, Matrix.trace_sum, Matrix.trace_mul_comm (familyColumns Y), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (finProdFinEquiv : Fin d × Fin d ≃ _), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
    familyColumns_apply]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

theorem multiplier_trace_real (n : ℕ) :
    ((M.multiplier n).trace.re : ℂ) = (M.multiplier n).trace := by
  let D := familyCovariance (M.X n)
  have he : (M.multiplier n).trace = (M.R n * D).trace := by
    rw [multiplier, familyPairing_trace, image, applyToFamily, familyColumns_columnFamily,
      Matrix.mul_assoc]
    rfl
  have hr : star (M.R n) = M.R n :=
    (resolvent_posDef ((familyCovariance_posSemidef _).smul (M.positive n).le)).isHermitian
  have hd : star D = D := (familyCovariance_posSemidef _).isHermitian
  have ht : star (M.R n * D).trace = (M.R n * D).trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hr, hd,
      Matrix.trace_mul_comm]
  rw [he]
  apply Complex.ext
  · rfl
  have hh := congrArg Complex.im ht
  simp only [Complex.star_def, Complex.conj_im] at hh
  rw [Complex.ofReal_im]
  linarith

theorem scalar_multiplier (hH : IsInfranormal H) (hu : U.HasMatrixGap) :
    Tendsto (fun n => ‖matrixVector (M.multiplier n -
      (1 / 2 : ℝ) • (1 : ComplexMatrix (U.size n)))‖) (hyperfilter ℕ) (𝓝 0) := by
  let r (n) := normalizedTrace (M.multiplier n)
  have ht := (hu M.multiplier M.multiplier_contractive (M.multiplier_commutes hH)).sqrt
  rw [Real.sqrt_zero] at ht
  have hs := (M.multiplier_trace.sub_const (1 / 2)).abs
  rw [sub_self, abs_zero] at hs
  have hh := ht.add hs
  rw [add_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  have he : (M.multiplier n).trace / U.size n = (r n : ℂ) := by
    simp only [r, normalizedTrace, Complex.ofReal_div, M.multiplier_trace_real,
      Complex.ofReal_natCast]
  rw [Real.sqrt_sq (norm_nonneg _), he, Complex.coe_smul]
  let I : ComplexMatrix (U.size n) := 1
  have hI : ‖matrixVector I‖ = 1 := matrixVector_unitary_norm (U.positive n) 1
  have hv : M.multiplier n - (1 / 2 : ℝ) • I =
      (M.multiplier n - r n • I) + (r n - 1 / 2) • I := by
    rw [sub_smul, sub_add_sub_cancel]
  rw [hv, matrixVector_add]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [matrixVector_real_smul, hI, mul_one]

end MaximizingFamily

end

end B0191
