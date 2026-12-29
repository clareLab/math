module

public import B0189.Petz.GramMatrix

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem posSemidef_smul_one_sub_mul_conjTranspose {Y : Matrix ι κ ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : (c • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef) :
    (c • (1 : Matrix ι ι ℂ) - Y * Yᴴ).PosSemidef := by
  apply posSemidef_smul_one_sub_of_norm_le (isHermitian_mul_conjTranspose_self Y)
  have he := l2_opNorm_conjTranspose_mul_self Yᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at he
  rw [he, ← l2_opNorm_conjTranspose_mul_self]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap (Yᴴ * Y) hc
    (posSemidef_conjTranspose_mul_self Y).nonneg).2
  rw [Algebra.algebraMap_eq_smul_one]
  exact h

theorem posSemidef_sub_fromRows {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    {t : ℝ} (ht : 0 < t) {W : Matrix κ ι ℂ} (hW : Wᴴ * W = t ^ 4 • (1 : Matrix ι ι ℂ)) :
    (fromBlocks ((1 + t ^ 2) • (1 : Matrix ι ι ℂ)) 0 0
      (((1 + t ^ 2) * t ^ 2) • (1 : Matrix κ κ ℂ)) -
      fromRows P W * (fromRows P W)ᴴ).PosSemidef := by
  let Y := fromRows P (t⁻¹ • W)
  let C := fromBlocks (1 : Matrix ι ι ℂ) 0 0 (t • (1 : Matrix κ κ ℂ))
  have hCY : C * Y = fromRows P W := by
    simp [C, Y, fromBlocks_mul_fromRows, Matrix.smul_mul, smul_smul, ht.ne']
  have hC : Cᴴ = C := by simp [C, fromBlocks_conjTranspose]
  have hCC : C * C = fromBlocks 1 0 0 (t ^ 2 • (1 : Matrix κ κ ℂ)) := by
    simp [C, fromBlocks_multiply, smul_smul, sq]
  have hY : ( (1 + t ^ 2) • (1 : Matrix ι ι ℂ) - Yᴴ * Y).PosSemidef := by
    have hP' : Pᴴ = P := hP.isSelfAdjoint
    have ht' : t⁻¹ * t⁻¹ * t ^ 4 = t ^ 2 := by field_simp
    unfold Y
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, hP', hP.isIdempotentElem.eq, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hW, smul_smul, smul_smul, ht', add_smul, one_smul,
      add_sub_add_right_eq_sub]
    exact posSemidef_of_isSelfAdjoint_of_idempotent
      (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hP.isSelfAdjoint) (by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.isIdempotentElem.eq,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, sub_self, sub_zero])
  have h := (posSemidef_smul_one_sub_mul_conjTranspose (by positivity)
    hY).mul_mul_conjTranspose_same C
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.mul_assoc C Y, hCY, Matrix.mul_assoc, ← conjTranspose_mul, hCY, hC, hCC,
    fromBlocks_smul, smul_zero, smul_zero, smul_smul] at h
  exact h

theorem le_re_trace_rpow_fromRows {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (W : Matrix κ ι ℂ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (P.rank : ℝ) ≤
      (cfc (fun x : ℝ => x ^ q) (fromRows P W * (fromRows P W)ᴴ)).trace.re := by
  rw [trace_cfc_mul_conjTranspose (f := fun x => x ^ q) _ (Real.zero_rpow hq.ne')]
  have h := re_trace_le_re_trace_rpow (posSemidef_conjTranspose_mul_self (fromRows P W))
    hP.isSelfAdjoint hP.isIdempotentElem.eq (by
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
        show Pᴴ = P from hP.isSelfAdjoint, hP.isIdempotentElem.eq, add_sub_cancel_left]
      exact posSemidef_conjTranspose_mul_self _) hq hq1
  rwa [trace_eq_rank hP.isIdempotentElem, Complex.natCast_re] at h

end B0189

end
