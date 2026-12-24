module

public import B0033.Core.ThreePoint.Replace

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n : ℕ}

theorem fromBlocks_diag_mul {m l : Type*} [Fintype m] [Fintype l] (A A' : Matrix m m ℂ)
    (D D' : Matrix l l ℂ) :
    fromBlocks A 0 0 D * fromBlocks A' 0 0 D' = fromBlocks (A * A') 0 0 (D * D') := by
  rw [fromBlocks_multiply]
  simp

theorem fromBlocks_diag_add {m l : Type*} (A A' : Matrix m m ℂ) (D D' : Matrix l l ℂ) :
    fromBlocks A 0 0 D + fromBlocks A' 0 0 D' = fromBlocks (A + A') 0 0 (D + D') := by
  rw [fromBlocks_add]
  simp

theorem fromBlocks_diag_smul {m l : Type*} (c : ℂ) (A : Matrix m m ℂ) (D : Matrix l l ℂ) :
    c • fromBlocks A 0 0 D = fromBlocks (c • A) 0 0 (c • D) := by
  rw [fromBlocks_smul]
  simp

theorem g0_fromBlocks_diag {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] (A : Matrix m m ℂ) (D : Matrix l l ℂ) :
    g0 (fromBlocks A 0 0 D) = fromBlocks (g0 A) 0 0 (g0 D) := by
  unfold g0
  rw [fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_smul, fromBlocks_diag_smul,
    fromBlocks_diag_sub, fromBlocks_diag_add, fromBlocks_diag_smul]

theorem g0_conj {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (W : Matrix m l ℂ) (hW : Wᴴ * W = 1) (M : Matrix l l ℂ) :
    g0 (W * M * Wᴴ) = W * g0 M * Wᴴ := by
  have h2 : W * M * Wᴴ * (W * M * Wᴴ) = W * (M * M) * Wᴴ := by
    calc W * M * Wᴴ * (W * M * Wᴴ) = W * M * (Wᴴ * W) * M * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (M * M) * Wᴴ := by
          rw [hW, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h3 : W * M * Wᴴ * (W * M * Wᴴ) * (W * M * Wᴴ) = W * (M * M * M) * Wᴴ := by
    rw [h2]
    calc W * (M * M) * Wᴴ * (W * M * Wᴴ) = W * (M * M) * (Wᴴ * W) * M * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (M * M * M) * Wᴴ := by
          rw [hW, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  unfold g0
  rw [h3, h2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul]

theorem trace_g0_conj {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (W : Matrix m l ℂ) (hW : Wᴴ * W = 1) (M : Matrix l l ℂ) :
    trace (g0 (W * M * Wᴴ)) = trace (g0 M) := by
  rw [g0_conj W hW, trace_mul_cycle, hW, Matrix.one_mul]

theorem qm_pt_qm (T : Fin 3 → Mat n) :
    qm n * pt T * qm n = fromBlocks (qh n * (blockDiagonal fun w => rnd (gA (T w))) * qh n) 0 0
      (qv n * pv T * qv n) := by
  rw [qm, pt, fromBlocks_multiply, fromBlocks_multiply]
  simp [pv]

theorem trace_g0_horizontal (T : Fin 3 → Mat n) :
    trace (g0 (qh n * (blockDiagonal fun w => rnd (gA (T w))) * qh n)) = trace (g0 (ma T)) := by
  have e : qh n * (blockDiagonal fun w => rnd (gA (T w))) * qh n = wmh n * ma T * (wmh n)ᴴ := by
    rw [ma, ← wmh_conj, qh]
    simp only [Matrix.mul_assoc]
  rw [e, trace_g0_conj _ wmh_unit]

theorem trace_g0_vertical (T : Fin 3 → Mat n) :
    trace (g0 (qv n * pv T * qv n)) = trace (pv T) - n + trace (g0 (mb T)) := by
  have hc := pv_isStarProjection T
  have hch : (pv T)ᴴ = pv T := hc.isSelfAdjoint.star_eq
  have hcc : pv T * pv T = pv T := hc.isIdempotentElem.eq
  have hQv2 : qv n * qv n = qv n := qv_isStarProjection.isIdempotentElem.eq
  have e1 : qv n * pv T * qv n = (qv n * pv T) * (qv n * pv T)ᴴ := by
    rw [conjTranspose_mul, hch, qv_isHermitian.eq]
    rw [show qv n * pv T * (pv T * qv n) = qv n * (pv T * pv T) * qv n by
      simp only [Matrix.mul_assoc], hcc]
  have e2 : (qv n * pv T)ᴴ * (qv n * pv T) =
      pv T - (pv T * wmv n) * (pv T * wmv n)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hch, qv_isHermitian.eq]
    rw [show pv T * qv n * (qv n * pv T) = pv T * (qv n * qv n) * pv T by
      simp only [Matrix.mul_assoc], hQv2, qv]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hcc]
    simp only [Matrix.mul_assoc]
  have hEZ : pv T * (pv T * wmv n) = pv T * wmv n := by
    rw [← Matrix.mul_assoc, hcc]
  have hZZ : (pv T * wmv n)ᴴ * (pv T * wmv n) = 1 - mb T := by
    rw [conjTranspose_mul, hch, show (wmv n)ᴴ * pv T * (pv T * wmv n) =
      (wmv n)ᴴ * (pv T * pv T) * wmv n by simp only [Matrix.mul_assoc], hcc, pv,
      wmv_conj, mb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [e1, trace_g0_mul_conjTranspose, e2, trace_g0_proj_sub hc hEZ, hZZ, sub_sub_cancel,
    Fintype.card_fin]

theorem three_point_exact (T : Fin 3 → Mat n) :
    trace (g0 (qm n * pt T * qm n)) =
      trace (g0 (ma T)) + trace (pv T) - n + trace (g0 (mb T)) := by
  rw [qm_pt_qm, g0_fromBlocks_diag, trace_fromBlocks, trace_g0_horizontal,
    trace_g0_vertical]
  ring

end

end B0033
