module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0142

open Matrix Finset Filter Topology Set

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_rows_one (C : Matrix ι ι ℝ) (s : Finset ι) :
    det (Matrix.of fun i j ↦ if i ∈ s then C i j else if i = j then (1 : ℝ) else 0) =
      det (C.submatrix (Subtype.val : s → ι) Subtype.val) := by
  rw [← det_reindex_self (Equiv.sumCompl (· ∈ s)).symm]
  have h : reindex (Equiv.sumCompl (· ∈ s)).symm (Equiv.sumCompl (· ∈ s)).symm
      (Matrix.of fun i j ↦ if i ∈ s then C i j else if i = j then (1 : ℝ) else 0) =
      fromBlocks (C.submatrix (Subtype.val : s → ι) Subtype.val)
        (C.submatrix (Subtype.val : s → ι) (Subtype.val : {i // i ∉ s} → ι)) 0 1 := by
    ext (i | i) (j | j)
    · simp [i.2]
    · simp [i.2]
    · have hij : (i : ι) ≠ j := fun h ↦ i.2 (h ▸ j.2)
      simp [i.2, hij]
    · by_cases hij : i = j
      · subst hij
        simp [i.2]
      · have hij2 : (i : ι) ≠ j := fun h ↦ hij (Subtype.ext h)
        simp [i.2, hij, hij2]
  rw [h, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem detRowAlternating_piecewise (l : ι → ℝ) (C : Matrix ι ι ℝ) (s : Finset ι) :
    detRowAlternating (s.piecewise (fun i j ↦ l i * C i j)
      fun i j ↦ if i = j then (1 : ℝ) else 0) =
      (∏ i ∈ s, l i) * det (C.submatrix (Subtype.val : s → ι) Subtype.val) := by
  have h : (s.piecewise (fun i j ↦ l i * C i j) fun i j ↦ if i = j then (1 : ℝ) else 0) =
      fun i ↦ (if i ∈ s then l i else 1) •
        (fun i j ↦ if i ∈ s then C i j else if i = j then (1 : ℝ) else 0) i := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [h, AlternatingMap.map_smul_univ, Fintype.prod_ite_mem, smul_eq_mul]
  congr 1
  exact det_rows_one C s

theorem det_one_add_diagonal_mul (l : ι → ℝ) (C : Matrix ι ι ℝ) :
    det (1 + diagonal l * C) =
      ∑ s : Finset ι, (∏ i ∈ s, l i) * det (C.submatrix (Subtype.val : s → ι) Subtype.val) := by
  have h : (1 + diagonal l * C : Matrix ι ι ℝ) =
      Matrix.of ((fun i j ↦ l i * C i j) + fun i j ↦ if i = j then (1 : ℝ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [diagonal_mul, add_comm]
    · simp [diagonal_mul, hij, add_comm]
  rw [h]
  change detRowAlternating ((fun i j ↦ l i * C i j) + fun i j ↦ if i = j then (1 : ℝ) else 0) = _
  rw [AlternatingMap.map_add_univ]
  exact Finset.sum_congr rfl fun s _ ↦ detRowAlternating_piecewise l C s

omit [Fintype ι] in
theorem det_submatrix_empty (C : Matrix ι ι ℝ) :
    det (C.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val) = 1 := by
  have : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
  exact det_isEmpty

theorem one_le_det_one_add_diagonal_mul {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) : 1 ≤ det (1 + diagonal l * C) := by
  rw [det_one_add_diagonal_mul]
  have h := Finset.single_le_sum
    (f := fun s : Finset ι ↦ (∏ i ∈ s, l i) * det (C.submatrix (Subtype.val : s → ι) Subtype.val))
    (fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ hl i)
      (hC.submatrix _).det_nonneg) (Finset.mem_univ ∅)
  simpa [det_submatrix_empty] using h

theorem one_le_det_one_add {C : Matrix ι ι ℝ} (hC : C.PosSemidef) : 1 ≤ det (1 + C) := by
  simpa using one_le_det_one_add_diagonal_mul (l := fun _ ↦ 1) (fun _ ↦ zero_le_one) hC

theorem det_le_det_add {X Y : Matrix ι ι ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    det X ≤ det (X + Y) := by
  by_cases h : IsUnit (det X)
  · obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hY
    set U : Matrix ι (Fin m) ℝ := Matrix.of fun i k ↦ v k i with hU
    have hYU : Y = U * Uᵀ := by
      rw [hv]
      ext i j
      rw [Matrix.mul_apply, Matrix.sum_apply]
      simp [U, vecMulVec_apply]
    have hZ : (Uᵀ * X⁻¹ * U).PosSemidef := by
      simpa using hX.inv.conjTranspose_mul_mul_same U
    rw [hYU, det_add_mul U Uᵀ h]
    have h1 : 1 ≤ det (1 + Uᵀ * X⁻¹ * U) := one_le_det_one_add hZ
    nlinarith [hX.det_nonneg]
  · have h0 : det X = 0 := by simpa [isUnit_iff_ne_zero] using h
    rw [h0]
    exact (hX.add hY).det_nonneg

end Expansion

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaleOffDiagonalBlocks (p : ι → Prop) [DecidablePred p] (τ : ℝ) (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if (p i ↔ p j) then M i j else τ * M i j

omit [Fintype ι] [DecidableEq ι] in
theorem scaleOffDiagonalBlocks_one (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ) :
    scaleOffDiagonalBlocks p 1 M = M := by
  ext i j
  simp [scaleOffDiagonalBlocks]

omit [Fintype ι] in
theorem scaleOffDiagonalBlocks_add_smul_one (p : ι → Prop) [DecidablePred p] (t ε : ℝ)
    (M : Matrix ι ι ℝ) :
    scaleOffDiagonalBlocks p t (M + ε • 1) = scaleOffDiagonalBlocks p t M + ε • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [scaleOffDiagonalBlocks]
  · simp [scaleOffDiagonalBlocks, one_apply_ne hij]

theorem det_scaleOffDiagonalBlocks_le_of_posDef (p : ι → Prop) [DecidablePred p]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) (hτ : τ ≤ 1) :
    det (scaleOffDiagonalBlocks p τ M) ≤ det (scaleOffDiagonalBlocks p σ M) := by
  set e := (Equiv.sumCompl p).symm with he
  set P := M.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)
    with hPdef
  set Q := M.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // ¬ p i} → ι)
    with hQdef
  set R := M.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)
    with hRdef
  have hsymm : ∀ i j, M i j = M j i := fun i j ↦ by
    simpa using (hM.isHermitian.apply i j).symm
  have hP : P.PosDef := by
    exact hM.submatrix Subtype.val_injective
  have : Invertible P := hP.isUnit.invertible
  have hblock : ∀ t : ℝ, reindex e e (scaleOffDiagonalBlocks p t M) =
      fromBlocks P (t • Q) (t • Qᴴ) R := by
    intro t
    ext (i | i) (j | j)
    · simp [e, P, scaleOffDiagonalBlocks, i.2, j.2]
    · simp [e, Q, scaleOffDiagonalBlocks, i.2, j.2]
    · simp [e, Q, scaleOffDiagonalBlocks, i.2, j.2, hsymm (i : ι) j]
    · simp [e, R, scaleOffDiagonalBlocks, i.2, j.2]
  have hdet : ∀ t : ℝ, det (scaleOffDiagonalBlocks p t M) =
      det P * det (R - t ^ 2 • (Qᴴ * P⁻¹ * Q)) := by
    intro t
    rw [← det_reindex_self e, hblock, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hN : (Qᴴ * P⁻¹ * Q).PosSemidef := hP.inv.posSemidef.conjTranspose_mul_mul_same Q
  have hRN : (R - Qᴴ * P⁻¹ * Q).PosSemidef := by
    have h1 : (reindex e e M).PosSemidef := (posSemidef_submatrix_equiv e.symm).mpr hM.posSemidef
    have h2 := hblock 1
    rw [scaleOffDiagonalBlocks_one, one_smul, one_smul] at h2
    rw [h2] at h1
    exact (PosDef.fromBlocks₁₁ Q R hP).mp h1
  have hτ' : (R - τ ^ 2 • (Qᴴ * P⁻¹ * Q)).PosSemidef := by
    have e1 : R - τ ^ 2 • (Qᴴ * P⁻¹ * Q) =
        (R - Qᴴ * P⁻¹ * Q) + (1 - τ ^ 2) • (Qᴴ * P⁻¹ * Q) := by
      rw [sub_smul, one_smul]
      abel
    rw [e1]
    exact hRN.add (hN.smul (by nlinarith))
  have key : det (R - τ ^ 2 • (Qᴴ * P⁻¹ * Q)) ≤ det (R - σ ^ 2 • (Qᴴ * P⁻¹ * Q)) := by
    have h3 := det_le_det_add hτ' (hN.smul (show 0 ≤ τ ^ 2 - σ ^ 2 by nlinarith))
    have e2 : R - τ ^ 2 • (Qᴴ * P⁻¹ * Q) + (τ ^ 2 - σ ^ 2) • (Qᴴ * P⁻¹ * Q) =
        R - σ ^ 2 • (Qᴴ * P⁻¹ * Q) := by
      rw [sub_smul]
      abel
    rwa [e2] at h3
  rw [hdet, hdet]
  exact mul_le_mul_of_nonneg_left key hP.det_pos.le

theorem antitoneOn_det_scaleOffDiagonalBlocks (p : ι → Prop) [DecidablePred p]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    AntitoneOn (fun τ ↦ det (scaleOffDiagonalBlocks p τ M)) (Icc 0 1) := by
  intro σ hσ τ hτ hστ
  have hlim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ det (scaleOffDiagonalBlocks p t M +
      (1 / ((n : ℝ) + 1)) • (1 : Matrix ι ι ℝ))) atTop
      (𝓝 (det (scaleOffDiagonalBlocks p t M))) := by
    intro t
    have hc : Continuous fun ε : ℝ ↦
        det (scaleOffDiagonalBlocks p t M + ε • (1 : Matrix ι ι ℝ)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    simpa [Function.comp_def] using (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto' (hlim τ) (hlim σ) fun n ↦ ?_
  have hpos : (M + (1 / ((n : ℝ) + 1)) • (1 : Matrix ι ι ℝ)).PosDef :=
    PosDef.posSemidef_add hM (PosDef.one.smul (by positivity))
  rw [← scaleOffDiagonalBlocks_add_smul_one, ← scaleOffDiagonalBlocks_add_smul_one]
  exact det_scaleOffDiagonalBlocks_le_of_posDef p hpos hσ.1 hστ hτ.2

end Blocks

end B0142
