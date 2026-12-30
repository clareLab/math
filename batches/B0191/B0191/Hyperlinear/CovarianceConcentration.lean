module

public import B0191.Hyperlinear.CovarianceSplitting

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
theorem applyToFamily_double_sub (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    applyToFamily (R + R - 1) X = applyToFamily R X + applyToFamily R X - X := by
  rw [applyToFamily_sub_left]
  unfold applyToFamily
  rw [Matrix.one_mul, columnFamily_familyColumns, Matrix.add_mul]
  rfl

theorem norm_double_sub (X Y : ι → ComplexMatrix d) :
    ‖familyVector (Y + Y - X)‖ = 2 * ‖familyVector ((1 / 2 : ℝ) • X) - familyVector Y‖ := by
  have he : Y + Y - X = (2 : ℂ) • (Y - (1 / 2 : ℝ) • X) := by
    rw [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      smul_sub, smul_smul, two_smul]
    norm_num
  rw [he, map_smul, map_sub, norm_smul, norm_sub_rev]
  norm_num

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

def remainder (n : ℕ) := applyToFamily (M.R n + M.R n - 1) (M.X n)

theorem remainder_bound (n : ℕ) :
    ‖familyVector (M.remainder n)‖ ≤ 2 *
      (‖matrixVector (M.multiplier n - (1 / 2 : ℝ) • (1 : ComplexMatrix (U.size n)))‖ +
      ‖familyVector (fun i => M.X n i * M.multiplier n) - familyVector (M.image n)‖) := by
  rw [remainder, applyToFamily_double_sub, norm_double_sub]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _
    (familyVector (fun i => M.X n i * M.multiplier n)) _).trans
      (add_le_add_left ?_ _)) (by norm_num)
  rw [norm_sub_rev, ← map_sub]
  have he : (fun i => M.X n i * M.multiplier n) - (1 / 2 : ℝ) • M.X n =
      fun i => M.X n i * (M.multiplier n - (1 / 2 : ℝ) • (1 : ComplexMatrix (U.size n))) := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, mul_sub, mul_smul_comm, mul_one]
  rw [he]
  exact (M.contractive n).2 _

theorem remainder_tendsto (hH : IsInfranormal H) (hu : U.HasMatrixGap) :
    Tendsto (fun n => ‖familyVector (M.remainder n)‖) (hyperfilter ℕ) (𝓝 0) := by
  have ht := ((M.scalar_multiplier hH hu).add M.multiplier_approximation).const_mul 2
  rw [add_zero, mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) M.remainder_bound ht

end MaximizingFamily

end

end B0191
