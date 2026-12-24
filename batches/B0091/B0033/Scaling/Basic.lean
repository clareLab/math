module

public import B0033.Analysis.Cubic
public import B0033.Analysis.Graph
public import B0033.Analysis.LogDet

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {m n : ℕ}

@[ext]
structure MatrixPairs (m n : ℕ) where
  F : Fin m → Mat n
  G : Fin m → Mat n
  unit : ∀ i, IsUnit (G i - F i)

def MatrixPairs.act (P : MatrixPairs m n) (g₁ g₂ : GL (Fin n) ℂ) : MatrixPairs m n where
  F i := (g₂ : Mat n) * P.F i * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)
  G i := (g₂ : Mat n) * P.G i * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)
  unit i := by
    simpa only [mul_sub, sub_mul] using (g₂.isUnit.mul (P.unit i)).mul (g₁⁻¹).isUnit

def logDetTerm (F G : Mat n) : ℝ :=
  Real.log (Complex.normSq (det (G - F))) - Real.log (det (gS F)).re - Real.log (det (gS G)).re

def MatrixPairs.logDetSum (P : MatrixPairs m n) : ℝ := ∑ i, logDetTerm (P.F i) (P.G i)

def MatrixPairs.meanA (P : MatrixPairs m n) : Mat n := (m : ℂ)⁻¹ • ∑ i, (gA (P.F i) + gA (P.G i))

def MatrixPairs.meanC (P : MatrixPairs m n) : Mat n := (m : ℂ)⁻¹ • ∑ i, (gC (P.F i) + gC (P.G i))

theorem MatrixPairs.act_act (P : MatrixPairs m n) (g₁ g₂ h₁ h₂ : GL (Fin n) ℂ) :
    (P.act g₁ g₂).act h₁ h₂ = P.act (h₁ * g₁) (h₂ * g₂) := by
  apply MatrixPairs.ext <;> funext i <;>
    simp only [MatrixPairs.act, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

def graphCols (F G : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 F G

def gADiag (F G : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (gA F) 0 0 (gA G)

theorem graphCols_gADiag_conj (F G : Mat n) :
    graphCols F G * gADiag F G * (graphCols F G)ᴴ = graphProj F + graphProj G := by
  simp only [graphCols, gADiag, graphProj, gC, fromBlocks_multiply, fromBlocks_conjTranspose,
    fromBlocks_add, conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
    add_zero, zero_add]

theorem det_graphCols (F G : Mat n) : det (graphCols F G) = det (G - F) := by
  simp [graphCols]

theorem det_gADiag (F G : Mat n) : det (gADiag F G) = det (gA F) * det (gA G) :=
  det_fromBlocks_zero₂₁ _ _ _

theorem det_gA (X : Mat n) : det (gA X) = (det (gS X))⁻¹ := by
  have h : det (gA X) * det (gS X) = 1 := by rw [← det_mul, gA_mul_gS, det_one]
  exact eq_inv_of_mul_eq_one_left h

theorem det_gS_re_pos (X : Mat n) : 0 < (det (gS X)).re := det_re_pos (gS_posDef X)

theorem det_gS_eq (X : Mat n) : det (gS X) = ((det (gS X)).re : ℂ) :=
  det_eq_ofReal (gS_posDef X).isHermitian

theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem det_pair_sum (F G : Mat n) :
    det (graphProj F + graphProj G) =
      ((Complex.normSq (det (G - F)) / ((det (gS F)).re * (det (gS G)).re) : ℝ) : ℂ) := by
  have hF := det_gS_eq F
  have hG := det_gS_eq G
  set sF := (det (gS F)).re
  set sG := (det (gS G)).re
  rw [← graphCols_gADiag_conj, det_mul, det_mul, det_conjTranspose, det_graphCols, det_gADiag,
    det_gA, det_gA, hF, hG]
  have hc := star_mul_self_eq_normSq (det (G - F))
  push_cast
  rw [← hc]
  ring

theorem pair_sum_nonneg (F G : Mat n) : 0 ≤ graphProj F + graphProj G :=
  add_nonneg (graphProj_nonneg F) (graphProj_nonneg G)

theorem pair_sum_le_two (F G : Mat n) : graphProj F + graphProj G ≤ 2 := by
  have h := add_le_add (graphProj_le_one F) (graphProj_le_one G)
  rwa [one_add_one_eq_two] at h

theorem det_le_of_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (h0 : 0 ≤ T) (h2 : T ≤ 2) : (det T).re ≤ 2 ^ Fintype.card ι := by
  have hH := isHermitian_of_nonneg h0
  rw [det_eq_prod_eig hH, Complex.ofReal_re]
  have hle : ∏ i, hH.eigenvalues i ≤ ∏ _i : ι, (2 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact spectrum_nonneg h0 _ (hH.eigenvalues_mem_spectrum_real i)
    · exact spectrum_le_of_le hH (by rw [map_ofNat]; exact h2) _
        (hH.eigenvalues_mem_spectrum_real i)
  rw [Finset.prod_const, Finset.card_univ] at hle
  exact hle

theorem normSq_det_sub_le (F G : Mat n) :
    Complex.normSq (det (G - F)) ≤ 4 ^ n * (det (gS F)).re * (det (gS G)).re := by
  have h := det_le_of_le_two (pair_sum_nonneg F G) (pair_sum_le_two F G)
  rw [det_pair_sum, Complex.ofReal_re, Fintype.card_sum, Fintype.card_fin] at h
  have hF := det_gS_re_pos F
  have hG := det_gS_re_pos G
  rw [div_le_iff₀ (mul_pos hF hG)] at h
  have e : (2 : ℝ) ^ (n + n) = 4 ^ n := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [e] at h
  rw [mul_assoc]
  exact h

theorem det_ne_zero_of_isUnit {X : Mat n} (h : IsUnit X) : det X ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp h).ne_zero

theorem logDetTerm_le (F G : Mat n) (h : IsUnit (G - F)) : logDetTerm F G ≤ n * Real.log 4 := by
  have h0 : 0 < Complex.normSq (det (G - F)) := Complex.normSq_pos.mpr (det_ne_zero_of_isUnit h)
  have hF := det_gS_re_pos F
  have hG := det_gS_re_pos G
  have h4 : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  have hl := Real.log_le_log h0 (normSq_det_sub_le F G)
  rw [Real.log_mul (mul_pos h4 hF).ne' hG.ne', Real.log_mul h4.ne' hF.ne', Real.log_pow] at hl
  unfold logDetTerm
  linarith

theorem MatrixPairs.logDetSum_le (P : MatrixPairs m n) : P.logDetSum ≤ m * n * Real.log 4 := by
  unfold MatrixPairs.logDetSum
  calc ∑ i, logDetTerm (P.F i) (P.G i) ≤ ∑ _i : Fin m, (n : ℝ) * Real.log 4 :=
        Finset.sum_le_sum fun i _ => logDetTerm_le _ _ (P.unit i)
    _ = m * n * Real.log 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem pair_sum_posDef (F G : Mat n) (h : IsUnit (G - F)) :
    (graphProj F + graphProj G).PosDef := by
  rw [(pair_sum_nonneg F G).posSemidef.posDef_iff_det_ne_zero, det_pair_sum]
  have h0 : 0 < Complex.normSq (det (G - F)) := Complex.normSq_pos.mpr (det_ne_zero_of_isUnit h)
  exact Complex.ofReal_ne_zero.mpr
    (div_pos h0 (mul_pos (det_gS_re_pos F) (det_gS_re_pos G))).ne'

theorem gC_add_posDef (F G : Mat n) (h : IsUnit (G - F)) : (gC F + gC G).PosDef := by
  have e : (graphProj F + graphProj G).submatrix Sum.inr Sum.inr = gC F + gC G := by
    ext i j
    simp [graphProj]
  rw [← e]
  exact (pair_sum_posDef F G h).submatrix Sum.inr_injective

theorem inv_natCast_pos (hm : 0 < m) : (0 : ℂ) < (m : ℂ)⁻¹ := by
  have e : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact Complex.zero_lt_real.mpr (inv_pos.mpr (by exact_mod_cast hm))

theorem posDef_smul {X : Mat n} (hX : X.PosDef) {c : ℂ} (hc0 : 0 ≤ c) (hc : c ≠ 0) :
    (c • X).PosDef := by
  rw [(smul_nonneg_complex hX.posSemidef.nonneg hc0).posSemidef.posDef_iff_det_ne_zero,
    det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (hX.posSemidef.posDef_iff_det_ne_zero.mp hX)

theorem posDef_avg {Y : Fin m → Mat n} (hm : 0 < m) (h : ∀ i, (Y i).PosDef) :
    ((m : ℂ)⁻¹ • ∑ i, Y i).PosDef :=
  posDef_smul (posDef_sum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i _ => h i)
    (inv_natCast_pos hm).le (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))

theorem avg_le {Y : Fin m → Mat n} {B : Mat n} (hm : 0 < m) (h : ∀ i, Y i ≤ B) :
    (m : ℂ)⁻¹ • ∑ i, Y i ≤ B := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have e : B - (m : ℂ)⁻¹ • ∑ i, Y i = (m : ℂ)⁻¹ • ∑ i, (B - Y i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm', one_smul]
  rw [← sub_nonneg, e]
  exact smul_nonneg_complex (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i))
    (inv_natCast_pos hm).le

theorem MatrixPairs.meanA_posDef (P : MatrixPairs m n) (hm : 0 < m) : P.meanA.PosDef :=
  posDef_avg hm fun _ => (gA_posDef _).add (gA_posDef _)

theorem MatrixPairs.meanC_posDef (P : MatrixPairs m n) (hm : 0 < m) : P.meanC.PosDef :=
  posDef_avg hm fun i => gC_add_posDef _ _ (P.unit i)

theorem MatrixPairs.meanA_le_two (P : MatrixPairs m n) (hm : 0 < m) : P.meanA ≤ 2 :=
  avg_le hm fun i => by
    have h := add_le_add (gA_le_one (P.F i)) (gA_le_one (P.G i))
    rwa [one_add_one_eq_two] at h

theorem MatrixPairs.meanC_le_two (P : MatrixPairs m n) (hm : 0 < m) : P.meanC ≤ 2 :=
  avg_le hm fun i => by
    have h := add_le_add (gC_le_one (P.F i)) (gC_le_one (P.G i))
    rwa [one_add_one_eq_two] at h

theorem MatrixPairs.trace_meanA_add_meanC (P : MatrixPairs m n) (hm : 0 < m) :
    trace P.meanA + trace P.meanC = 2 * n := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h : ∀ i, trace (gA (P.F i) + gA (P.G i)) + trace (gC (P.F i) + gC (P.G i)) = 2 * n := by
    intro i
    rw [trace_add, trace_add]
    linear_combination trace_gA_add_gC (P.F i) + trace_gA_add_gC (P.G i)
  unfold MatrixPairs.meanA MatrixPairs.meanC
  rw [trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add, trace_sum, trace_sum,
    ← Finset.sum_add_distrib]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end

end B0033
