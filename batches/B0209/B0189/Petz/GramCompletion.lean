module

public import B0189.Petz.RadiusSpectrum
public import B0189.ApproximateRank.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

section Norms

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem posSemidef_one_sub_mul_conjTranspose_rect {m k : Type} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Y : Matrix m k ℂ} (h : (1 - Yᴴ * Y).PosSemidef) :
    (1 - Y * Yᴴ).PosSemidef := by
  have h1 : Yᴴ * Y ≤ 1 := h
  have h2 := (CStarAlgebra.norm_le_one_iff_of_nonneg (Yᴴ * Y)
    (posSemidef_conjTranspose_mul_self Y).nonneg).2 h1
  have h3 : ‖Y * Yᴴ‖ ≤ 1 := by
    have e1 : ‖Yᴴ * Y‖ = ‖Y‖ * ‖Y‖ := l2_opNorm_conjTranspose_mul_self Y
    have e2 : ‖Y * Yᴴ‖ = ‖Yᴴ‖ * ‖Yᴴ‖ := by
      have := l2_opNorm_conjTranspose_mul_self Yᴴ
      rwa [conjTranspose_conjTranspose] at this
    rw [e2, l2_opNorm_conjTranspose, ← e1]
    exact h2
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (Y * Yᴴ)
    (posSemidef_self_mul_conjTranspose Y).nonneg).1 h3

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem posSemidef_sq_smul_one_sub {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hZ : ‖toEuclideanCLM (𝕜 := ℂ) Z‖ ≤ δ) :
    ((δ ^ 2) • (1 : Matrix ι ι ℂ) - Zᴴ * Z).PosSemidef := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ Zᴴ * Z := (posSemidef_conjTranspose_mul_self Z).nonneg
  have h1 : ‖Zᴴ * Z‖ ≤ δ ^ 2 := by
    rw [show Zᴴ * Z = star Z * Z from rfl, CStarRing.norm_star_mul_self, sq]
    have hZ' : ‖Z‖ = ‖toEuclideanCLM (𝕜 := ℂ) Z‖ := rfl
    rw [hZ']
    exact mul_le_mul hZ hZ (norm_nonneg _) hδ
  have h2 := (CStarAlgebra.norm_le_iff_le_algebraMap (Zᴴ * Z) (sq_nonneg δ) h0).1 h1
  rw [Algebra.algebraMap_eq_smul_one] at h2
  exact h2

end Norms

theorem re_trace_le_re_trace_rpow {ι : Type} [Fintype ι] [DecidableEq ι] {M P : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (hP : IsSelfAdjoint P) (hPP : P * P = P) (hMP : (M - P).PosSemidef)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : P.trace.re ≤ (cfc (fun r : ℝ => r ^ q) M).trace.re := by
  rw [trace_cfc_eq_sum hM.1, Complex.re_sum]
  conv_lhs => rw [← Matrix.mul_one P, ← sum_eigenvectorProjection hM.1, Matrix.mul_sum, trace_sum,
    Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.ofReal_re]
  have hQ := posSemidef_eigenvectorProjection hM.1 i
  have hp0 : 0 ≤ (P * eigenvectorProjection hM.1 i).trace.re :=
    re_trace_mul_nonneg_of_idempotent hP hPP hQ
  have hp1 : (P * eigenvectorProjection hM.1 i).trace.re ≤ 1 := by
    have hc : (1 - P).PosSemidef := posSemidef_of_isSelfAdjoint_of_idempotent
      (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hP) (by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, sub_self, sub_zero])
    have h := re_trace_mul_nonneg hc hQ
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, trace_eigenvectorProjection,
      Complex.one_re, sub_nonneg] at h
    exact h
  have hμ : (P * eigenvectorProjection hM.1 i).trace.re ≤ hM.1.eigenvalues i := by
    have h := re_trace_mul_nonneg hMP hQ
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg, mul_eigenvectorProjection,
      trace_smul, trace_eigenvectorProjection, Complex.smul_re, Complex.one_re, smul_eq_mul,
      mul_one] at h
    exact h
  calc (P * eigenvectorProjection hM.1 i).trace.re
      ≤ (P * eigenvectorProjection hM.1 i).trace.re ^ q := Real.self_le_rpow_of_le_one hp0 hp1 hq1
    _ ≤ hM.1.eigenvalues i ^ q := Real.rpow_le_rpow hp0 hμ hq0.le

private theorem smul_diagonal {ι : Type} [DecidableEq ι] (a : ℝ) (v : ι → ℂ) :
    a • diagonal v = diagonal (a • v) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem smul_one_eq_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℝ) :
    α • (1 : Matrix ι ι ℂ) = diagonal fun _ => (α : ℂ) := by
  rw [← diagonal_one, smul_diagonal]
  congr 1
  funext i
  rw [Pi.smul_apply, Complex.real_smul, mul_one]

theorem re_trace_rpow_smul_one {ι : Type} [Fintype ι] [DecidableEq ι] (α q : ℝ) :
    (cfc (fun r : ℝ => r ^ q) (α • (1 : Matrix ι ι ℂ))).trace.re = Fintype.card ι * α ^ q := by
  rw [smul_one_eq_diagonal, cfc_diagonal, trace_diagonal, Complex.re_sum]
  simp

end B0189

end
