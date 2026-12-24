module

public import B0033.Analysis.Order

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n : ℕ}

def gS (X : Mat n) : Mat n := 1 + Xᴴ * X

def gA (X : Mat n) : Mat n := (gS X)⁻¹

def gB (X : Mat n) : Mat n := X * gA X

def gC (X : Mat n) : Mat n := X * gA X * Xᴴ

def gK (X : Mat n) : Mat n := gA X - gA X * gA X

def graphProj (X : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (gA X) (gA X * Xᴴ) (X * gA X) (gC X)

theorem rank_add_le {m l : Type*} [Fintype m] [Fintype l] (A B : Matrix m l ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg {m l : Type*} [Fintype l] (A : Matrix m l ℂ) : (-A).rank = A.rank := by
  have e : -A = (-1 : ℂ) • A := by simp
  rw [e, rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))]

theorem gS_posDef (X : Mat n) : (gS X).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)

theorem isUnit_det_gS (X : Mat n) : IsUnit (gS X).det :=
  (isUnit_iff_isUnit_det _).mp (gS_posDef X).isUnit

theorem gA_mul_gS (X : Mat n) : gA X * gS X = 1 :=
  nonsing_inv_mul _ (isUnit_det_gS X)

theorem gS_mul_gA (X : Mat n) : gS X * gA X = 1 :=
  mul_nonsing_inv _ (isUnit_det_gS X)

theorem gA_pos (X : Mat n) : 0 ≤ gA X := (gS_posDef X).inv.posSemidef.nonneg

theorem gA_posDef (X : Mat n) : (gA X).PosDef := (gS_posDef X).inv

theorem gA_isHermitian (X : Mat n) : (gA X).IsHermitian := isHermitian_of_nonneg (gA_pos X)

theorem inv_one_add_eq_cfc {T : Mat n} (hT : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) :
    (1 + (c : ℂ) • T)⁻¹ = cfc (fun t : ℝ => (1 + c * t)⁻¹) T := by
  have hsa : IsSelfAdjoint T := (isHermitian_of_nonneg hT).isSelfAdjoint
  have hnn := spectrum_nonneg hT
  have hsm : (c : ℂ) • T = c • T := by
    ext i j
    simp [Complex.real_smul]
  have e1 : (1 : Mat n) + (c : ℂ) • T = cfc (fun t : ℝ => 1 + c * t) T := by
    rw [cfc_const_add (1 : ℝ) (fun t => c * t) T (continuousOn_spectrum _ _),
      cfc_const_mul_id c T, map_one, hsm]
  rw [e1]
  apply Matrix.inv_eq_left_inv
  rw [← cfc_mul (fun t : ℝ => (1 + c * t)⁻¹) (fun t : ℝ => 1 + c * t) T (continuousOn_spectrum _ _)
    (continuousOn_spectrum _ _), ← cfc_const_one ℝ T]
  apply cfc_congr
  intro t ht
  have h0 := hnn t ht
  have h1 : (1 : ℝ) + c * t ≠ 0 := (by nlinarith [mul_nonneg hc h0] : (0 : ℝ) < 1 + c * t).ne'
  simp [h1]

theorem gA_eq_cfc (X : Mat n) : gA X = cfc (fun t : ℝ => (1 + t)⁻¹) (Xᴴ * X) := by
  have h := inv_one_add_eq_cfc (conjTranspose_mul_self_nonneg X) zero_le_one
  simp only [Complex.ofReal_one, one_smul, one_mul] at h
  exact h

theorem gA_two (X : Mat n) : gA ((2 : ℂ) • X) = cfc (fun t : ℝ => (1 + 4 * t)⁻¹) (Xᴴ * X) := by
  have h := inv_one_add_eq_cfc (conjTranspose_mul_self_nonneg X) (c := 4) (by norm_num)
  have e : gS ((2 : ℂ) • X) = 1 + ((4 : ℝ) : ℂ) • (Xᴴ * X) := by
    unfold gS
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  unfold gA
  rw [e]
  exact h

theorem gA_le_one (X : Mat n) : gA X ≤ 1 := by
  rw [gA_eq_cfc]
  apply cfc_le_one
  intro t ht
  have := spectrum_nonneg (conjTranspose_mul_self_nonneg X) t ht
  exact inv_le_one_of_one_le₀ (by linarith)

theorem mul_gA (X : Mat n) : X * gA X = gA Xᴴ * X := by
  have h1 : X * gS X = gS Xᴴ * X := by
    unfold gS
    rw [conjTranspose_conjTranspose]
    noncomm_ring
  calc X * gA X = gA Xᴴ * gS Xᴴ * X * gA X := by rw [gA_mul_gS, Matrix.one_mul]
    _ = gA Xᴴ * (X * gS X) * gA X := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = gA Xᴴ * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc, gS_mul_gA, Matrix.mul_one]

theorem gC_eq (X : Mat n) : gC X = 1 - gA Xᴴ := by
  have h : X * Xᴴ = gS Xᴴ - 1 := by
    unfold gS
    rw [conjTranspose_conjTranspose]
    abel
  unfold gC
  rw [mul_gA, Matrix.mul_assoc, h, Matrix.mul_sub, gA_mul_gS, Matrix.mul_one]

theorem gK_eq_gB (X : Mat n) : gK X = (gB X)ᴴ * gB X := by
  have h : Xᴴ * X = gS X - 1 := by
    unfold gS
    abel
  unfold gK gB
  rw [conjTranspose_mul, (gA_isHermitian X).eq, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, h,
    Matrix.sub_mul, gS_mul_gA, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]

theorem gK_conjTranspose (X : Mat n) : gK Xᴴ = gB X * (gB X)ᴴ := by
  have h := gC_eq X
  unfold gC at h
  unfold gK gB
  rw [conjTranspose_mul, (gA_isHermitian X).eq]
  calc gA Xᴴ - gA Xᴴ * gA Xᴴ = gA Xᴴ * (1 - gA Xᴴ) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = gA Xᴴ * (X * gA X * Xᴴ) := by rw [h]
    _ = X * gA X * (gA X * Xᴴ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_gA]
        simp only [Matrix.mul_assoc]

theorem trace_gK_conjTranspose (X : Mat n) : trace (gK Xᴴ) = trace (gK X) := by
  rw [gK_conjTranspose, gK_eq_gB, trace_mul_comm]

theorem gC_le_one (X : Mat n) : gC X ≤ 1 := by
  rw [gC_eq]
  exact sub_le_self _ (gA_pos _)

theorem gC_nonneg (X : Mat n) : 0 ≤ gC X := by
  have h := conjTranspose_conj_nonneg (gA_pos X) Xᴴ
  rwa [conjTranspose_conjTranspose] at h

theorem graphProj_isStarProjection (X : Mat n) : IsStarProjection (graphProj X) := by
  have hA := (gA_isHermitian X).eq
  have hAS := gA_mul_gS X
  refine ⟨?_, ?_⟩
  · show graphProj X * graphProj X = graphProj X
    unfold graphProj gC
    rw [fromBlocks_multiply]
    congr 1
    · calc gA X * gA X + gA X * Xᴴ * (X * gA X) = gA X * gS X * gA X := by
            unfold gS
            noncomm_ring
        _ = gA X := by rw [hAS, Matrix.one_mul]
    · calc gA X * (gA X * Xᴴ) + gA X * Xᴴ * (X * gA X * Xᴴ) = gA X * gS X * (gA X * Xᴴ) := by
            unfold gS
            noncomm_ring
        _ = gA X * Xᴴ := by rw [hAS, Matrix.one_mul]
    · calc X * gA X * gA X + X * gA X * Xᴴ * (X * gA X) = X * (gA X * gS X) * gA X := by
            unfold gS
            noncomm_ring
        _ = X * gA X := by rw [hAS, Matrix.mul_one]
    · calc X * gA X * (gA X * Xᴴ) + X * gA X * Xᴴ * (X * gA X * Xᴴ) =
            X * (gA X * gS X) * (gA X * Xᴴ) := by
            unfold gS
            noncomm_ring
        _ = X * gA X * Xᴴ := by rw [hAS, Matrix.mul_one, Matrix.mul_assoc]
  · show star (graphProj X) = graphProj X
    unfold graphProj gC
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA, Matrix.mul_assoc]

theorem graphProj_le_one (X : Mat n) : graphProj X ≤ 1 := by
  have h := (graphProj_isStarProjection X).one_sub
  have h2 : (1 - graphProj X) = (1 - graphProj X)ᴴ * (1 - graphProj X) := by
    rw [← star_eq_conjTranspose, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  rw [← sub_nonneg, h2]
  exact conjTranspose_mul_self_nonneg _

theorem graphProj_nonneg (X : Mat n) : 0 ≤ graphProj X := by
  have h := graphProj_isStarProjection X
  have h2 : graphProj X = (graphProj X)ᴴ * graphProj X := by
    rw [← star_eq_conjTranspose, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  rw [h2]
  exact conjTranspose_mul_self_nonneg _

theorem trace_gA_add_gC (X : Mat n) : trace (gA X) + trace (gC X) = n := by
  have h : Xᴴ * X = gS X - 1 := by
    unfold gS
    abel
  unfold gC
  rw [trace_mul_cycle, h, Matrix.sub_mul, gS_mul_gA, Matrix.one_mul, trace_sub, trace_one,
    Fintype.card_fin]
  ring

theorem gA_sub_eq (X Y : Mat n) : gA Y - gA X = gA Y * (gS X - gS Y) * gA X := by
  rw [Matrix.mul_sub, Matrix.sub_mul, gA_mul_gS Y, Matrix.one_mul, Matrix.mul_assoc, gS_mul_gA X,
    Matrix.mul_one]

theorem gS_sub_eq (X Y : Mat n) : gS X - gS Y = -((Y - X)ᴴ * X + Yᴴ * (Y - X)) := by
  unfold gS
  rw [conjTranspose_sub]
  noncomm_ring

theorem rank_gA_sub_le (X Y : Mat n) : (gA Y - gA X).rank ≤ 2 * (Y - X).rank := by
  rw [gA_sub_eq, gS_sub_eq]
  calc (gA Y * -((Y - X)ᴴ * X + Yᴴ * (Y - X)) * gA X).rank
      ≤ (-((Y - X)ᴴ * X + Yᴴ * (Y - X))).rank :=
        (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = ((Y - X)ᴴ * X + Yᴴ * (Y - X)).rank := rank_neg _
    _ ≤ ((Y - X)ᴴ * X).rank + (Yᴴ * (Y - X)).rank := rank_add_le _ _
    _ ≤ (Y - X).rank + (Y - X).rank :=
        add_le_add ((rank_mul_le_left _ _).trans (rank_conjTranspose _).le)
          (rank_mul_le_right _ _)
    _ = 2 * (Y - X).rank := by ring

theorem gA_sub_bounds (X Y : Mat n) : -1 ≤ gA Y - gA X ∧ gA Y - gA X ≤ 1 := by
  constructor
  · rw [← sub_nonneg]
    have e : gA Y - gA X - -1 = gA Y + (1 - gA X) := by abel
    rw [e]
    exact add_nonneg (gA_pos Y) (sub_nonneg.mpr (gA_le_one X))
  · rw [← sub_nonneg]
    have e : 1 - (gA Y - gA X) = (1 - gA Y) + gA X := by abel
    rw [e]
    exact add_nonneg (sub_nonneg.mpr (gA_le_one Y)) (gA_pos X)

theorem abs_trace_gA_sub_le (X Y : Mat n) : |(trace (gA Y - gA X)).re| ≤ 2 * (Y - X).rank := by
  obtain ⟨h1, h2⟩ := gA_sub_bounds X Y
  calc |(trace (gA Y - gA X)).re| ≤ (gA Y - gA X).rank :=
        abs_trace_le_rank ((gA_isHermitian Y).sub (gA_isHermitian X)) h1 h2
    _ ≤ 2 * (Y - X).rank := by exact_mod_cast rank_gA_sub_le X Y

theorem trace_sq_gA_sub_le (X Y : Mat n) :
    (trace ((gA Y - gA X) * (gA Y - gA X))).re ≤ 2 * (Y - X).rank := by
  obtain ⟨h1, h2⟩ := gA_sub_bounds X Y
  calc (trace ((gA Y - gA X) * (gA Y - gA X))).re ≤ (gA Y - gA X).rank :=
        trace_sq_le_rank ((gA_isHermitian Y).sub (gA_isHermitian X)) h1 h2
    _ ≤ 2 * (Y - X).rank := by exact_mod_cast rank_gA_sub_le X Y

theorem trace_gK_le_sub_two_smul (X : Mat n) :
    3 / 4 * (trace (gK X)).re ≤ (trace (gA X)).re - (trace (gA ((2 : ℂ) • X))).re := by
  have hT : 0 ≤ Xᴴ * X := conjTranspose_mul_self_nonneg X
  have hH := isHermitian_of_nonneg hT
  have hev : ∀ i, 0 ≤ hH.eigenvalues i :=
    fun i => spectrum_nonneg hT _ (hH.eigenvalues_mem_spectrum_real i)
  have hAA : gA X * gA X = cfc (fun t : ℝ => (1 + t)⁻¹ * (1 + t)⁻¹) (Xᴴ * X) := by
    rw [gA_eq_cfc, ← cfc_mul _ _ _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  unfold gK
  rw [trace_sub, Complex.sub_re, hAA, gA_two, gA_eq_cfc, re_trace_cfc hH, re_trace_cfc hH,
    re_trace_cfc hH, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := hev i
  have h1 : (0 : ℝ) < 1 + hH.eigenvalues i := by linarith
  have h4 : (0 : ℝ) < 1 + 4 * hH.eigenvalues i := by linarith
  rw [← sub_nonneg]
  have e : (1 + hH.eigenvalues i)⁻¹ - (1 + 4 * hH.eigenvalues i)⁻¹ -
      3 / 4 * ((1 + hH.eigenvalues i)⁻¹ - (1 + hH.eigenvalues i)⁻¹ * (1 + hH.eigenvalues i)⁻¹) =
      9 / 4 * hH.eigenvalues i / ((1 + hH.eigenvalues i) ^ 2 * (1 + 4 * hH.eigenvalues i)) := by
    field_simp
    ring
  rw [e]
  positivity

end

end B0033
