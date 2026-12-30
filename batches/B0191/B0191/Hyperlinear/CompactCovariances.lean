module

public import B0191.Hyperlinear.CovarianceBounds

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {d : ℕ} {G : Type}

theorem continuous_entryEquiv_symm (d : ℕ) :
    Continuous (fun x : MatrixSpace d => (entryEquiv d).symm x) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun x : MatrixSpace d => x (i, j))
  fun_prop

theorem covarianceBounds_trace_le (hd : 0 < d) {S : Finset G}
    {U : G → UnitaryMatrix d} {ε : ℝ} (hε : 0 ≤ ε)
    {D : ComplexMatrix (d * d)} (h : covarianceBounds S U ε D) :
    D.trace.re ≤ d := by
  obtain ⟨X, rfl, hx, _⟩ := exists_family_of_covarianceBounds hε h
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hx.norm_le hd) 2
  rw [← familyCovariance_trace, one_pow, div_le_iff₀ (by exact_mod_cast hd), one_mul] at hh
  exact hh

theorem isCompact_covarianceBounds (hd : 0 < d) (S : Finset G) (U : G → UnitaryMatrix d)
    {ε : ℝ} (hε : 0 ≤ ε) : IsCompact {D | covarianceBounds S U ε D} := by
  let f (z : MatrixSpace (d * d)) := (entryEquiv (d * d)).symm z
  let g (z : MatrixSpace (d * d)) := f z * star (f z)
  have hc : Continuous g := (continuous_entryEquiv_symm _).mul
    (continuous_entryEquiv_symm _).star
  have hb := (isCompact_closedBall (0 : MatrixSpace (d * d)) (Real.sqrt d)).image hc
  refine hb.of_isClosed_subset (isClosed_covarianceBounds S U ε) ?_
  intro D hD
  change covarianceBounds S U ε D at hD
  have ht := covarianceBounds_trace_le hd hε hD
  obtain ⟨X, rfl⟩ := exists_columnFamily hD.1
  let M := familyColumns X
  refine ⟨entries M, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), entries_inner,
    Matrix.trace_mul_comm]
  exact ht

theorem identity_covarianceBounds (S : Finset G) (U : G → UnitaryMatrix d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    covarianceBounds S U ε (familyCovariance (fun _ : Unit => (1 : ComplexMatrix d))) := by
  rw [covarianceBounds_iff S U hε]
  constructor
  · apply isContractiveFamily_of_sums
    · simpa using (show (0 : ComplexMatrix d).PosSemidef from Matrix.PosSemidef.zero)
    · simpa using (show (0 : ComplexMatrix d).PosSemidef from Matrix.PosSemidef.zero)
  · intro g _
    have he : (fun _ : Unit => (U g).val * 1 - 1 * (U g).val) =
        (0 : Unit → ComplexMatrix d) := by ext; simp
    rw [familyDisplacement_eq, he, map_zero, norm_zero]
    exact hε

end

end B0191
