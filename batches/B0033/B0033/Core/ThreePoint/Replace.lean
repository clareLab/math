module

public import B0033.Core.ThreePoint.Blocks

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n : ℕ}

theorem re_trace_le_of_le {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℂ} (h : X ≤ Y) :
    (trace X).re ≤ (trace Y).re := by
  have h0 := trace_re_nonneg (sub_nonneg.mpr h)
  rw [trace_sub, Complex.sub_re] at h0
  linarith

theorem trace_conj_idem {m : Type*} [Fintype m] {Q : Matrix m m ℂ} (hQ : Q * Q = Q)
    (X : Matrix m m ℂ) : trace (Q * X * Q) = trace (Q * X) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ]

theorem trace_qh_mul (X : Matrix (I3 n) (I3 n) ℂ) :
    trace (qh n * X) = trace ((wmh n)ᴴ * X * wmh n) := by
  rw [qh, Matrix.mul_assoc, trace_mul_comm]

theorem trace_qv_mul (X : Matrix (I3 n) (I3 n) ℂ) :
    trace (qv n * X) = trace X - trace ((wmv n)ᴴ * X * wmv n) := by
  rw [qv, Matrix.sub_mul, Matrix.one_mul, trace_sub, Matrix.mul_assoc, trace_mul_comm (wmv n)]

theorem re_trace_smul_sum (c : ℝ) (Y : Fin 3 → Mat n) :
    (trace ((c : ℂ) • ∑ k, Y k)).re = c * ∑ k, (trace (Y k)).re := by
  rw [trace_smul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]

theorem inv_three_complex : (3 : ℂ)⁻¹ = ((1 / 3 : ℝ) : ℂ) := by
  push_cast
  ring

theorem jm_mul_jm : jm n * jm n = 1 := by
  rw [jm, fromBlocks_multiply, ← fromBlocks_one]
  simp

theorem jm_conj_diag (A D : Matrix (I3 n) (I3 n) ℂ) :
    jm n * fromBlocks A 0 0 D * jm n = fromBlocks A 0 0 D := by
  rw [jm, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem jm_conj_off (B C : Matrix (I3 n) (I3 n) ℂ) :
    jm n * fromBlocks 0 B C 0 * jm n = -fromBlocks 0 B C 0 := by
  rw [jm, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  simp

theorem qm_pd_qm (T : Fin 3 → Mat n) :
    qm n * pd T * qm n = fromBlocks (qh n * (blockDiagonal fun w => gA (T w)) * qh n) 0 0
      (qv n * (blockDiagonal fun w => gC (T w)) * qv n) := by
  rw [qm, pd, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem qm_po_qm (T : Fin 3 → Mat n) :
    qm n * po T * qm n = fromBlocks 0
      (qh n * (blockDiagonal fun w => gA (T w) * (T w)ᴴ) * qv n)
      (qv n * (blockDiagonal fun w => gB (T w)) * qh n) 0 := by
  rw [qm, po, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem blockDiagonal_gB_conjTranspose (T : Fin 3 → Mat n) :
    (blockDiagonal fun w => gB (T w))ᴴ = blockDiagonal fun w => gA (T w) * (T w)ᴴ := by
  rw [blockDiagonal_conjTranspose]
  congr 1
  funext w
  rw [gB, conjTranspose_mul, (gA_isHermitian _).eq]

theorem qh_isHermitian : (qh n).IsHermitian := qh_isStarProjection.isSelfAdjoint

theorem qv_isHermitian : (qv n).IsHermitian := qv_isStarProjection.isSelfAdjoint

theorem trace_offdiag_aux (B : Matrix (I3 n) (I3 n) ℂ) :
    (trace (fromBlocks 0 (qh n * Bᴴ * qv n) (qv n * B * qh n) 0 *
      fromBlocks 0 (qh n * Bᴴ * qv n) (qv n * B * qh n) 0)).re ≤
      2 * (trace ((B * qh n)ᴴ * (B * qh n))).re := by
  have hQv : qv n * qv n = qv n := qv_isStarProjection.isIdempotentElem.eq
  have hZh : (B * qh n)ᴴ = qh n * Bᴴ := by
    rw [conjTranspose_mul, qh_isHermitian.eq]
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  rw [trace_fromBlocks, trace_mul_comm (qv n * B * qh n), Complex.add_re]
  have e : qh n * Bᴴ * qv n * (qv n * B * qh n) = (B * qh n)ᴴ * qv n * (B * qh n) := by
    rw [hZh]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (qv n) (qv n), hQv]
  rw [e]
  have h := re_trace_le_of_le (conj_le qv_isStarProjection.le_one (B * qh n))
  rw [Matrix.mul_one] at h
  linarith

theorem trace_gB_mul_qh_sq (T : Fin 3 → Mat n) :
    (trace (((blockDiagonal fun w => gB (T w)) * qh n)ᴴ *
      ((blockDiagonal fun w => gB (T w)) * qh n))).re =
      1 / 3 * ∑ w, (trace (gK (T w))).re := by
  have hQh : qh n * qh n = qh n := qh_isStarProjection.isIdempotentElem.eq
  have hK : (blockDiagonal fun w => gB (T w))ᴴ * blockDiagonal (fun w => gB (T w)) =
      blockDiagonal fun w => gK (T w) := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    congr 1
    funext w
    rw [gK_eq_gB]
  have e : ((blockDiagonal fun w => gB (T w)) * qh n)ᴴ * ((blockDiagonal fun w => gB (T w)) * qh n)
      = qh n * ((blockDiagonal fun w => gB (T w))ᴴ * blockDiagonal fun w => gB (T w)) * qh n := by
    rw [conjTranspose_mul, qh_isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [e, hK, trace_conj_idem hQh, trace_qh_mul, wmh_conj, inv_three_complex, re_trace_smul_sum]

theorem trace_offdiag_sq_le (T : Fin 3 → Mat n) :
    (trace ((qm n * po T * qm n) * (qm n * po T * qm n))).re ≤
      2 / 3 * ∑ w, (trace (gK (T w))).re := by
  rw [qm_po_qm, ← blockDiagonal_gB_conjTranspose]
  have h := trace_offdiag_aux (blockDiagonal fun w => gB (T w))
  rw [trace_gB_mul_qh_sq] at h
  linarith

theorem rnd_adj_bounds (X : Mat n) :
    -((2 : ℂ) • gK Xᴴ) ≤ gC X - (1 - rnd (gA Xᴴ)) ∧ gC X - (1 - rnd (gA Xᴴ)) ≤ (2 : ℂ) • gK Xᴴ := by
  obtain ⟨b1, b2⟩ := rnd_sub_bounds (gA Xᴴ) (gA_pos _) (gA_le_one _)
  have e : gC X - (1 - rnd (gA Xᴴ)) = -(gA Xᴴ - rnd (gA Xᴴ)) := by
    rw [gC_eq]
    abel
  rw [e]
  exact ⟨neg_le_neg b2, by have := neg_le_neg b1; rwa [neg_neg] at this⟩

theorem three_point_round (T : Fin 3 → Mat n) :
    |(trace (g0 (qm n * pd T * qm n))).re - (trace (g0 (qm n * pt T * qm n))).re| ≤
      73 / 8 * ∑ w, (trace (gK (T w))).re := by
  obtain ⟨Kh, hKh⟩ : ∃ Kh : Matrix (I6 n) (I6 n) ℂ,
      Kh = fromBlocks (blockDiagonal fun w => (2 : ℂ) • gK (T w)) 0 0
        (blockDiagonal fun w => (2 : ℂ) • gK (T w)ᴴ) := ⟨_, rfl⟩
  have ed : pd T - pt T = fromBlocks (blockDiagonal fun w => gA (T w) - rnd (gA (T w))) 0 0
      (blockDiagonal fun w => gC (T w) - (1 - rnd (gA (T w)ᴴ))) := by
    rw [pd, pt, fromBlocks_diag_sub, ← blockDiagonal_sub, ← blockDiagonal_sub]
    rfl
  have eK : -Kh = fromBlocks (blockDiagonal fun w => -((2 : ℂ) • gK (T w))) 0 0
      (blockDiagonal fun w => -((2 : ℂ) • gK (T w)ᴴ)) := by
    rw [hKh, fromBlocks_neg, ← blockDiagonal_neg, ← blockDiagonal_neg, neg_zero]
    rfl
  have hb1 : -Kh ≤ pd T - pt T := by
    rw [ed, eK]
    exact fromBlocks_diag_le
      (blockDiagonal_le fun w => (rnd_sub_bounds _ (gA_pos _) (gA_le_one _)).1)
      (blockDiagonal_le fun w => (rnd_adj_bounds (T w)).1)
  have hb2 : pd T - pt T ≤ Kh := by
    rw [ed, hKh]
    exact fromBlocks_diag_le
      (blockDiagonal_le fun w => (rnd_sub_bounds _ (gA_pos _) (gA_le_one _)).2)
      (blockDiagonal_le fun w => (rnd_adj_bounds (T w)).2)
  have hconj : ∀ {A B : Matrix (I6 n) (I6 n) ℂ}, A ≤ B → qm n * A * qm n ≤ qm n * B * qm n :=
    fun h => by
      have := conj_le h (qm n)
      rwa [qm_isHermitian.eq] at this
  have h1 := hconj hb1
  have h2 := hconj hb2
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul] at h1
  rw [Matrix.mul_sub, Matrix.sub_mul] at h2
  have hM := trace_g0_sub_le (conj_qm_nonneg (pd_nonneg T)) (conj_qm_le_one (pd_le_one T))
    (conj_qm_nonneg (pt_isStarProjection T).nonneg)
    (conj_qm_le_one (pt_isStarProjection T).le_one) h1 h2
  have hQm : qm n * qm n = qm n := qm_isStarProjection.isIdempotentElem.eq
  have htr : (trace (qm n * Kh * qm n)).re = 2 * ∑ w, (trace (gK (T w))).re := by
    rw [trace_conj_idem hQm, hKh, qm, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [trace_fromBlocks, trace_qh_mul, trace_qv_mul, wmh_conj, wmv_conj, inv_three_complex,
      trace_blockDiagonal]
    rw [Complex.add_re, Complex.sub_re, re_trace_smul_sum, re_trace_smul_sum, Complex.re_sum]
    simp only [trace_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, trace_gK_conjTranspose]
    rw [← Finset.mul_sum]
    ring
  rw [htr] at hM
  linarith

theorem three_point_offdiag (T : Fin 3 → Mat n) :
    (trace (g0 (qm n * pm T * qm n))).re - (trace (g0 (qm n * pd T * qm n))).re ≤
      7 / 2 * ∑ w, (trace (gK (T w))).re := by
  have hsplit : qm n * pm T * qm n = qm n * pd T * qm n + qm n * po T * qm n := by
    rw [pm_eq, Matrix.mul_add, Matrix.add_mul]
  have hPo : (po T).IsHermitian := by
    have h1 : (pm T).IsHermitian := (pm_isStarProjection T).isSelfAdjoint
    have h2 : (pd T).IsHermitian := isHermitian_of_nonneg (pd_nonneg T)
    have e : po T = pm T - pd T := by rw [pm_eq]; abel
    rw [e]
    exact h1.sub h2
  have hXo : (qm n * po T * qm n).IsHermitian := by
    show (qm n * po T * qm n)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, qm_isHermitian.eq, hPo.eq, Matrix.mul_assoc]
  have hd : jm n * (qm n * pd T * qm n) * jm n = qm n * pd T * qm n := by
    rw [qm_pd_qm, jm_conj_diag]
  have ho : jm n * (qm n * po T * qm n) * jm n = -(qm n * po T * qm n) := by
    rw [qm_po_qm, jm_conj_off]
  have hoff := trace_g0_offdiag_le jm_mul_jm hd ho hXo (conj_qm_le_one (pd_le_one T))
  rw [← hsplit] at hoff
  have hsq := trace_offdiag_sq_le T
  linarith

end

end B0033
