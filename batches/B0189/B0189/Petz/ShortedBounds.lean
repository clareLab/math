module

public import B0189.Petz.ShortedOperator

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

section Bounds

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posSemidef_one_sub_rpow_half_mul_inv_mul {B T : Matrix ι ι ℂ} (hB : B.PosSemidef)
    (hT : T.PosDef) (hBT : (T - B).PosSemidef) :
    (1 - cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) B * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T *
      cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) B).PosSemidef := by
  set R := cfc (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T with hRdef
  have hRh : Rᴴ = R := cfc_predicate (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T
  have hRR : R * R = cfc (fun r : ℝ => r ^ (-1 : ℝ)) T := by
    rw [hRdef, cfc_rpow_mul_cfc_rpow hT]
    norm_num
  have hRTR : R * T * R = 1 := by
    conv_lhs => rw [← cfc_rpow_one_eq hT.1]
    rw [hRdef, cfc_rpow_mul_cfc_rpow hT, cfc_rpow_mul_cfc_rpow hT]
    norm_num
    exact cfc_const_one ℝ T (show IsSelfAdjoint T from hT.1)
  set sB := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) B with hsBdef
  have hsBh : sBᴴ = sB := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) B
  have hsBB : sB * sB = B := cfc_rpow_half_mul_self hB
  have h1 : (1 - (sB * R)ᴴ * (sB * R)).PosSemidef := by
    have h := hBT.conjTranspose_mul_mul_same R
    rw [hRh, Matrix.mul_sub, Matrix.sub_mul, hRTR] at h
    rwa [conjTranspose_mul, hRh, hsBh,
      show R * sB * (sB * R) = R * (sB * sB) * R by simp only [Matrix.mul_assoc], hsBB]
  have h2 := posSemidef_one_sub_mul_conjTranspose h1
  rwa [conjTranspose_mul, hRh, hsBh,
    show sB * R * (R * sB) = sB * (R * R) * sB by simp only [Matrix.mul_assoc], hRR] at h2

theorem eigenvectorProjection_mul_cfc {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ)
    (j : ι) : eigenvectorProjection hM j * cfc f M = f (hM.eigenvalues j) •
      eigenvectorProjection hM j := by
  rw [cfc_eq_sum_eigenvectorProjection hM]
  exact mul_sum_smul_of_resolution _ _ (eigenvectorProjection_mul hM) j

variable {T Q : Matrix ι ι ℂ} (hT : T.PosDef) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)

include hT hQ in
theorem supportProjection_compression_mul :
    supportProjection (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q) * Q = Q := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  set P' := 1 - supportProjection M with hP'
  have hP'h : P'ᴴ = P' := by
    rw [hP', conjTranspose_sub, conjTranspose_one,
      show (supportProjection M)ᴴ = _ from isSelfAdjoint_supportProjection M]
  have hP'M : P' * M = 0 := by
    rw [hP', Matrix.sub_mul, Matrix.one_mul, supportProjection_mul hM.1, sub_self]
  set Th := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) T
  set Tmh := cfc (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T with hTmh
  have hTmhh : Tmhᴴ = Tmh := cfc_predicate (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T
  have hThTmh : Th * Tmh = 1 := by
    rw [cfc_rpow_mul_cfc_rpow hT]
    norm_num
    exact cfc_const_one ℝ T (show IsSelfAdjoint T from hT.1)
  have hTmhTmh : Tmh * Tmh = cfc (fun r : ℝ => r ^ (-1 : ℝ)) T := by
    rw [hTmh, cfc_rpow_mul_cfc_rpow hT]
    norm_num
  have hX : (Tmh * Q * P')ᴴ * (Tmh * Q * P') = 0 := by
    rw [conjTranspose_mul, conjTranspose_mul, hP'h, show Qᴴ = Q from hQ, hTmhh,
      show P' * (Q * Tmh) * (Tmh * Q * P') = P' * (Q * (Tmh * Tmh) * Q) * P' by
        simp only [Matrix.mul_assoc], hTmhTmh, ← hMdef, hP'M, Matrix.zero_mul]
  have hX0 := conjTranspose_mul_self_eq_zero.1 hX
  have hQP' : Q * P' = 0 := by
    rw [← Matrix.one_mul (Q * P'), ← hThTmh, Matrix.mul_assoc, ← Matrix.mul_assoc Tmh, hX0,
      Matrix.mul_zero]
  rw [hP', Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hQP'
  have h := congrArg conjTranspose hQP'
  rwa [conjTranspose_mul, show Qᴴ = Q from hQ,
    show (supportProjection M)ᴴ = _ from isSelfAdjoint_supportProjection M, eq_comm] at h

include hT hQ hQQ in
theorem posSemidef_sub_shortedOperator : (T - shortedOperator T Q).PosSemidef := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  set S := shortedOperator T Q with hSdef
  have hSh : Sᴴ = S := cfc_predicate (fun x : ℝ => x⁻¹) M
  have hSMS : S * M * S = S := by
    have hMid : M = cfc (fun x : ℝ => x) M := (cfc_id' ℝ M (show IsSelfAdjoint M from hM.1)).symm
    conv_lhs => rw [hMid]
    rw [hSdef, shortedOperator, ← hMdef, cfc_mul_cfc_eq hM.1, cfc_mul_cfc_eq hM.1]
    congr 1
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  set Th := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) T with hTh
  set Tmh := cfc (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T with hTmh
  have hThh : Thᴴ = Th := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) T
  have hTmhh : Tmhᴴ = Tmh := cfc_predicate (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T
  have hThTmh : Th * Tmh = 1 := by
    rw [hTh, hTmh, cfc_rpow_mul_cfc_rpow hT]
    norm_num
    exact cfc_const_one ℝ T (show IsSelfAdjoint T from hT.1)
  have hTmhTh : Tmh * Th = 1 := by
    rw [hTh, hTmh, cfc_rpow_mul_cfc_rpow hT]
    norm_num
    exact cfc_const_one ℝ T (show IsSelfAdjoint T from hT.1)
  have hTmhTmh : Tmh * Tmh = cfc (fun r : ℝ => r ^ (-1 : ℝ)) T := by
    rw [hTmh, cfc_rpow_mul_cfc_rpow hT]
    norm_num
  have hThTh : Th * Th = T := cfc_rpow_half_mul_self hT.posSemidef
  have hGG : (Tmh * Q)ᴴ * (Tmh * Q) = M := by
    rw [conjTranspose_mul, show Qᴴ = Q from hQ, hTmhh,
      show Q * Tmh * (Tmh * Q) = Q * (Tmh * Tmh) * Q by simp only [Matrix.mul_assoc], hTmhTmh]
  set R := (Tmh * Q) * S * (Tmh * Q)ᴴ with hR
  have hRR : R * R = R := by
    rw [hR, show Tmh * Q * S * (Tmh * Q)ᴴ * (Tmh * Q * S * (Tmh * Q)ᴴ) =
        Tmh * Q * (S * ((Tmh * Q)ᴴ * (Tmh * Q)) * S) * (Tmh * Q)ᴴ by
          simp only [Matrix.mul_assoc], hGG, hSMS]
  have hRh : IsSelfAdjoint R := by
    show Rᴴ = R
    rw [hR]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hSh, Matrix.mul_assoc]
  have h1R : (1 - R).PosSemidef := posSemidef_of_isSelfAdjoint_of_idempotent
    (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hRh) (by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hRR, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, sub_self, sub_zero])
  have h2 := h1R.conjTranspose_mul_mul_same Th
  rw [hThh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hThTh] at h2
  have hQS : Q * S = S := mul_shortedOperator hT hQ hQQ
  have hSQ : S * Q = S := shortedOperator_mul hT hQ hQQ
  rwa [hR, conjTranspose_mul, show Qᴴ = Q from hQ, hTmhh,
    show Th * (Tmh * Q * S * (Q * Tmh)) * Th = (Th * Tmh) * (Q * S * Q) * (Tmh * Th) by
      simp only [Matrix.mul_assoc], hThTmh, hTmhTh, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, hSQ, hQS] at h2

include hT hQ in
theorem posSemidef_shortedOperator_sub {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    (hBT : (T - B).PosSemidef) (hQB : Q * B = B) : (shortedOperator T Q - B).PosSemidef := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  have hS := posSemidef_shortedOperator hT hQ
  set S := shortedOperator T Q with hSdef
  have hBQ : B * Q = B := by
    have h := congrArg conjTranspose hQB
    rwa [conjTranspose_mul, hB.1.eq, show Qᴴ = Q from hQ] at h
  have h1Q : (1 - Q) * B = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQB, sub_self]
  have h1Q' : B * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hBQ, sub_self]
  set sB := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) B with hsBdef
  have hQsB : Q * sB = sB := by
    have h := mul_cfc_eq_zero hB.1 h1Q (f := fun r : ℝ => r ^ (1 / 2 : ℝ)) (by norm_num)
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hsBQ : sB * Q = sB := by
    have h := cfc_mul_eq_zero hB.1 h1Q' (f := fun r : ℝ => r ^ (1 / 2 : ℝ)) (by norm_num)
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  have hsBh : sBᴴ = sB := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) B
  have hsBB : sB * sB = B := cfc_rpow_half_mul_self hB
  have hN := posSemidef_one_sub_rpow_half_mul_inv_mul hB hT hBT
  rw [← hsBdef, show sB * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * sB = sB * M * sB by
    rw [hMdef, show sB * (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q) * sB =
      (sB * Q) * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * (Q * sB) by simp only [Matrix.mul_assoc],
      hsBQ, hQsB]] at hN
  set sM := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) M with hsMdef
  have hsMh : sMᴴ = sM := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) M
  have hsMM : sM * sM = M := cfc_rpow_half_mul_self hM
  have hY : (1 - (sM * sB)ᴴ * (sM * sB)).PosSemidef := by
    rwa [conjTranspose_mul, hsBh, hsMh,
      show sB * sM * (sM * sB) = sB * (sM * sM) * sB by simp only [Matrix.mul_assoc], hsMM]
  have hY2 := posSemidef_one_sub_mul_conjTranspose hY
  rw [conjTranspose_mul, hsBh, hsMh,
    show sM * sB * (sB * sM) = sM * (sB * sB) * sM by simp only [Matrix.mul_assoc], hsBB] at hY2
  set sS := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) S with hsSdef
  have hsSh : sSᴴ = sS := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) S
  have hsSS : sS * sS = S := cfc_rpow_half_mul_self hS
  have hsSM : sS * sM = supportProjection M := by
    rw [hsSdef, hSdef, shortedOperator, ← hMdef, cfc_cfc_eq hM.1, hsMdef, cfc_mul_cfc_eq hM.1,
      supportProjection, cfc_eq_sum_eigenvectorProjection hM.1,
      cfc_eq_sum_eigenvectorProjection hM.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hM.eigenvalues_nonneg k
    by_cases h0 : hM.1.eigenvalues k = 0
    · rw [h0]
      simp
    · rw [← Real.mul_rpow (inv_nonneg.2 hk) hk, inv_mul_cancel₀ h0, Real.one_rpow, ite_eq_right h0]
  have hMsS : sM * sS = supportProjection M := by
    have h := congrArg conjTranspose hsSM
    rwa [conjTranspose_mul, hsSh, hsMh,
      show (supportProjection M)ᴴ = _ from isSelfAdjoint_supportProjection M] at h
  have hPM := supportProjection_compression_mul hT hQ
  rw [← hMdef] at hPM
  have hPB : supportProjection M * B = B := by
    rw [← hQB, ← Matrix.mul_assoc, hPM]
  have hBP : B * supportProjection M = B := by
    have h := congrArg conjTranspose hPB
    rwa [conjTranspose_mul, hB.1.eq,
      show (supportProjection M)ᴴ = _ from isSelfAdjoint_supportProjection M] at h
  have h3 := hY2.conjTranspose_mul_mul_same sS
  rwa [hsSh, show sS * (1 - sM * B * sM) * sS = sS * sS - (sS * sM) * B * (sM * sS) by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc],
    hsSS, hsSM, hMsS, hPB, hBP] at h3

include hT hQ hQQ in
theorem re_trace_rpow_shortedOperator_le {q : ℝ} (hq : 0 < q) :
    (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) T *
        supportProjection (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q)).trace.re := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  have hQM : Q * M = M := by rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  rw [shortedOperator, ← hMdef, cfc_cfc_eq hM.1, trace_cfc_eq_sum hM.1, Complex.re_sum,
    trace_mul_comm, supportProjection, re_trace_cfc_mul hM.1]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.ofReal_re]
  set P := eigenvectorProjection hM.1 j with hPdef
  by_cases h0 : hM.1.eigenvalues j = 0
  · rw [h0, _root_.inv_zero, Real.zero_rpow hq.ne', ite_eq_left rfl, zero_mul]
  · rw [ite_eq_right h0, one_mul, trace_mul_comm]
    have hm : 0 < hM.1.eigenvalues j := (hM.eigenvalues_nonneg j).lt_of_ne (Ne.symm h0)
    have hMP : M * P = hM.1.eigenvalues j • P := mul_eigenvectorProjection hM.1 j
    have hQP : Q * P = P := by
      have hP : P = (hM.1.eigenvalues j)⁻¹ • (M * P) := by
        rw [hMP, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [hP, Matrix.mul_smul, ← Matrix.mul_assoc, hQM]
    have hPQ : P * Q = P := by
      have h := congrArg conjTranspose hQP
      rwa [conjTranspose_mul, show Pᴴ = P from isSelfAdjoint_eigenvectorProjection hM.1 j,
        show Qᴴ = Q from hQ] at h
    have htr : (cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * P).trace.re = hM.1.eigenvalues j := by
      rw [show (cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * P).trace = (M * P).trace by
        rw [hMdef, trace_mul_mul_mul_comm, Matrix.mul_assoc, hPQ, hQP], hMP, trace_smul,
        hPdef, trace_eigenvectorProjection, Complex.smul_re, Complex.one_re, smul_eq_mul,
        mul_one]
    have h1 := one_le_re_trace_rpow_mul_inv hT (isSelfAdjoint_eigenvectorProjection hM.1 j)
      (eigenvectorProjection_mul_self hM.1 j) (trace_eigenvectorProjection hM.1 j) hq
    rw [← hPdef, htr] at h1
    rw [Real.inv_rpow hm.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hm q)]
    exact h1

end Bounds

end B0189

end
