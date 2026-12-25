module

public import SelbergDefinitions.Interpolation.KOp
public import SelbergOrthogonality.Interpolation.UOp
public import SelbergOrthogonality.Interpolation.PieceFacts

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Selberg.Interpolation

structure JGood (D : Data) (Cb ε η σ₂ : ℝ) : Prop where
  short : ShortB D.b Cb ε
  growth : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η
  hCb : 0 ≤ Cb
  hε0 : 0 ≤ ε
  hε : ε ≤ 1 / 1000
  hη0 : 0 < η
  hη1 : η ≤ 1
  hησ : η ≤ σ₂ / 16
  hσv : σ₂ ≤ constructionVarpi
  pieces : ∀ I : Idx, D.Retained I → PieceOK (D.X I) (D.H I)

theorem lint_wt_split {u : ℝ → ℂ} {a b A B : ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * x ^ (-a)) ≤ ENNReal.ofReal A)
    (hB : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * x ^ (-b)) ≤ ENNReal.ofReal B) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * wt a b x) ≤ ENNReal.ofReal (A + B) := by
  have hAm : AEMeasurable (fun x => ENNReal.ofReal (‖u x‖ * x ^ (-a))) (volume.restrict (Ioi 0)) :=
    (hu.norm.mul (measurable_id.pow_const _).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * wt a b x)
      ≤ ∫⁻ x in Ioi 0, (ENNReal.ofReal (‖u x‖ * x ^ (-a)) + ENNReal.ofReal (‖u x‖ * x ^ (-b))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx => le_of_eq ?_
        have hx0 : (0 : ℝ) < x := hx
        unfold wt
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (rpow_nonneg hx0.le _))
          (mul_nonneg (norm_nonneg _) (rpow_nonneg hx0.le _))]
    _ = (∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * x ^ (-a))) +
          ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * x ^ (-b)) := lintegral_add_left' hAm _
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B := add_le_add hA hB
    _ = ENNReal.ofReal (A + B) := (ENNReal.ofReal_add hA0 hB0).symm

theorem coeFn_lin2 {a b : ℝ} (u v : Sp a b) (s t : ℝ) :
    (⇑(s • u + t • v) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] s • ⇑u + t • ⇑v := by
  filter_upwards [ae_sp (Lp.coeFn_add (s • u) (t • v)), ae_sp (Lp.coeFn_smul s u),
    ae_sp (Lp.coeFn_smul t v)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

theorem vec_decomp (z : Fin 2 → ℂ) :
    z = ∑ r : Fin 2, ((z r).re • (Pi.single r 1 : Fin 2 → ℂ) +
      (z r).im • (Pi.single r Complex.I : Fin 2 → ℂ)) := by
  funext r'
  fin_cases r' <;> simp [Pi.single_apply, Complex.real_smul, Complex.re_add_im]

namespace Data

variable (D : Data)

theorem Jp_tn (hL : 1 ≤ D.L) {Cb ε η σ₂ : ℝ} (hJ : JGood D Cb ε η σ₂) {I : Idx} (hI : D.Retained I)
    (z : Fin 2 → ℂ) {σ : ℝ} (hσ1 : σ₂ ≤ σ) (hσ2 : σ ≤ 1 / 10) :
    IntegrableOn (fun x => ‖D.Jp I z x‖ * x ^ (-σ)) (Ioi 0) ∧
      testNorm σ (D.Jp I z) ≤ CJ Cb η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖ := by
  obtain ⟨hX, hH, hHX, hXH, hYH, hinv⟩ := hJ.pieces I hI
  exact D.Jp_finNorm hL I z hJ.short hJ.growth hJ.hCb hJ.hε0 hJ.hε hJ.hη0 hJ.hη1
    (by have := hJ.hησ; linarith) hσ2 hX hH hHX hXH hYH hinv

theorem Jp_memLp (hL : 1 ≤ D.L) {Cb ε η σ₂ : ℝ} (hJ : JGood D Cb ε η σ₂) {I : Idx}
    (hI : D.Retained I) (z : Fin 2 → ℂ) : MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂) := by
  obtain ⟨hX, hH, hHX, hXH, hYH, hinv⟩ := hJ.pieces I hI
  have hσ0 : 0 ≤ σ₂ := by have := hJ.hη0; have := hJ.hησ; linarith
  have hv : constructionVarpi ≤ 1 / 10 := by unfold constructionVarpi; norm_num
  have hlog0 : 0 ≤ Real.log (D.X I) := Real.log_nonneg hX.le
  have hc := CJ_nonneg hJ.hCb hJ.hη0
  have hX0 : 0 < D.X I := by linarith
  have hA := D.Jp_total hL I z hJ.short hJ.growth hJ.hCb hJ.hε0 hJ.hε hJ.hη0 hJ.hη1
    (σ := constructionVarpi) (by have := hJ.hησ; have := hJ.hσv; linarith) hv hX hH hHX hXH hYH hinv
  have hB := D.Jp_total hL I z hJ.short hJ.growth hJ.hCb hJ.hε0 hJ.hε hJ.hη0 hJ.hη1
    (σ := σ₂) hJ.hησ (hJ.hσv.trans hv) hX hH hHX hXH hYH hinv
  exact memLp_of_bound (D.Jp_measurable hL I z).aestronglyMeasurable
    (lint_wt_split (D.Jp_measurable hL I z).aestronglyMeasurable
      (by have := rpow_nonneg hX0.le (-(3 * constructionVarpi / 16)); positivity)
      (by have := rpow_nonneg hX0.le (-(3 * σ₂ / 16)); positivity) hA hB)

theorem Jsp_ae {σ₂ : ℝ} {I : Idx} {z : Fin 2 → ℂ} (h : MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂)) :
    (⇑(D.Jsp σ₂ I z) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] D.Jp I z := by
  unfold Jsp
  rw [dite_eq_left h]
  exact ae_sp h.coeFn_toLp

theorem Jsp_add (hL : 1 ≤ D.L) {σ₂ : ℝ} {I : Idx}
    (hm : ∀ z, MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂)) (z w : Fin 2 → ℂ) :
    D.Jsp σ₂ I (z + w) = D.Jsp σ₂ I z + D.Jsp σ₂ I w := by
  apply Lp.ext
  rw [EventuallyEq, spM_ae]
  filter_upwards [D.Jsp_ae (hm (z + w)), D.Jsp_ae (hm z), D.Jsp_ae (hm w),
    ae_sp (Lp.coeFn_add (D.Jsp σ₂ I z) (D.Jsp σ₂ I w))] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, D.Jp_add hL]

theorem Jsp_smul (hL : 1 ≤ D.L) {σ₂ : ℝ} {I : Idx}
    (hm : ∀ z, MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂)) (c : ℝ) (z : Fin 2 → ℂ) :
    D.Jsp σ₂ I (c • z) = c • D.Jsp σ₂ I z := by
  apply Lp.ext
  rw [EventuallyEq, spM_ae]
  filter_upwards [D.Jsp_ae (hm (c • z)), D.Jsp_ae (hm z),
    ae_sp (Lp.coeFn_smul c (D.Jsp σ₂ I z))] with x h1 h2 h3
  rw [h3, Pi.smul_apply, h1, h2, D.Jp_smul hL]

def Kinv {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) :
    Sp constructionVarpi σ₂ →L[ℝ] Sp constructionVarpi σ₂ :=
  ↑(Units.oneSub (D.Uop hU hσ0 hσ) (by have := D.Uop_norm hU hσ0 hσ; linarith))⁻¹

theorem Kinv_eq {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2)
    (y : Sp constructionVarpi σ₂) :
    D.Kinv hU hσ0 hσ hδ y = y + D.Uop hU hσ0 hσ (D.Kinv hU hσ0 hσ hδ y) := by
  have hlt : ‖D.Uop hU hσ0 hσ‖ < 1 := by have := D.Uop_norm hU hσ0 hσ; linarith
  have h := (Units.oneSub (D.Uop hU hσ0 hσ) hlt).mul_inv
  rw [Units.val_oneSub] at h
  have h2 := ContinuousLinearMap.ext_iff.mp h y
  have h3 : D.Kinv hU hσ0 hσ hδ y - D.Uop hU hσ0 hσ (D.Kinv hU hσ0 hσ hδ y) = y := h2
  exact sub_eq_iff_eq_add.mp h3

def KI {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) (I : Idx)
    (z : Fin 2 → ℂ) : Sp constructionVarpi σ₂ :=
  D.Kinv hU hσ0 hσ hδ (D.Jsp σ₂ I z)

theorem KI_bounds (hL : 1 ≤ D.L) {Cb ε η σ₂ δ : ℝ} (hJ : JGood D Cb ε η σ₂) (hU : UGood D δ)
    (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) {I : Idx} (hI : D.Retained I)
    (z : Fin 2 → ℂ) :
    testNorm constructionVarpi (D.KI hU hσ0 hσ hδ I z) ≤
        2 * CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖ ∧
      testNorm σ₂ (D.KI hU hσ0 hσ hδ I z) ≤
        2 * CJ Cb η * D.X I ^ (-(3 * σ₂ / 16)) * Real.log (D.X I) * ‖z‖ := by
  set y := D.KI hU hσ0 hσ hδ I z with hyd
  have hm := D.Jp_memLp hL hJ hI z
  have hyeq : y = D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y := D.Kinv_eq hU hσ0 hσ hδ _
  have hae : (⇑y : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] D.Jp I z + D.U ⇑y := by
    have e : (⇑y : ℝ → ℂ) = ⇑(D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y) := by rw [← hyeq]
    filter_upwards [ae_sp (Lp.coeFn_add (D.Jsp σ₂ I z) (D.Uop hU hσ0 hσ y)), D.Jsp_ae hm,
      D.Ufun_ae hU hσ0 hσ y] with x h1 h2 h3
    have e2 : (⇑y : ℝ → ℂ) x = ⇑(D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y) x := congrFun e x
    rw [e2, h1, Pi.add_apply, h2, Pi.add_apply, D.Uop_apply, h3]
  have hv0 : (0 : ℝ) ≤ constructionVarpi := by unfold constructionVarpi; norm_num
  have hv4 : constructionVarpi ≤ 1 / 4 := by unfold constructionVarpi; norm_num
  have hv10 : constructionVarpi ≤ 1 / 10 := by unfold constructionVarpi; norm_num
  obtain ⟨hJa, hJa'⟩ := D.Jp_tn hL hJ hI z (σ := constructionVarpi) hJ.hσv hv10
  obtain ⟨hJb, hJb'⟩ := D.Jp_tn hL hJ hI z (σ := σ₂) le_rfl (hJ.hσv.trans hv10)
  obtain ⟨hUa, hUa'⟩ := D.U_tn hU (sp_int_a y) (sp_aesm y) hv0 hv4
  obtain ⟨hUb, hUb'⟩ := D.U_tn hU (sp_int_a y) (sp_aesm y) hσ0 hσ
  have ta := tn_add_ae hae hJa hUa (sp_aesm y)
  have tb := tn_add_ae hae hJb hUb (sp_aesm y)
  obtain ⟨hX, -, -, -, -, -⟩ := hJ.pieces I hI
  have hX0 : 0 < D.X I := by linarith
  have hlog0 : 0 ≤ Real.log (D.X I) := Real.log_nonneg hX.le
  have hc := CJ_nonneg hJ.hCb hJ.hη0
  have hty : 0 ≤ testNorm constructionVarpi (⇑y : ℝ → ℂ) := testNorm_nonneg _
  have hδ0 := hU.hδ
  have h1 : testNorm constructionVarpi (⇑y : ℝ → ℂ) ≤
      2 * CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖ := by
    have : δ * testNorm constructionVarpi (⇑y : ℝ → ℂ) ≤ testNorm constructionVarpi (⇑y : ℝ → ℂ) / 2 := by
      nlinarith
    linarith
  refine ⟨h1, ?_⟩
  have hpow : D.X I ^ (-(3 * constructionVarpi / 16)) ≤ D.X I ^ (-(3 * σ₂ / 16)) :=
    rpow_le_rpow_of_exponent_le hX.le (by have := hJ.hσv; linarith)
  have hP : 0 ≤ CJ Cb η * Real.log (D.X I) * ‖z‖ := by positivity
  have h2 : δ * testNorm constructionVarpi (⇑y : ℝ → ℂ) ≤
      CJ Cb η * D.X I ^ (-(3 * σ₂ / 16)) * Real.log (D.X I) * ‖z‖ := by
    have e1 : δ * testNorm constructionVarpi (⇑y : ℝ → ℂ) ≤
        δ * (2 * CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖) :=
      mul_le_mul_of_nonneg_left h1 hδ0
    have e2 : δ * (2 * CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖) ≤
        CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖ := by
      have hq : 0 ≤ CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖ := by
        have := rpow_nonneg hX0.le (-(3 * constructionVarpi / 16)); positivity
      nlinarith
    have e3 : CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖ ≤
        CJ Cb η * D.X I ^ (-(3 * σ₂ / 16)) * Real.log (D.X I) * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hpow hP
      nlinarith
    linarith
  linarith

def kfun {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) (I : Idx)
    (z : Fin 2 → ℂ) : ℝ → ℂ :=
  if D.Retained I then
    ∑ r : Fin 2, ((z r).re • ⇑(D.KI hU hσ0 hσ hδ I (Pi.single r 1)) +
      (z r).im • ⇑(D.KI hU hσ0 hσ hδ I (Pi.single r Complex.I)))
  else 0

def klin {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) (I : Idx) :
    (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ) where
  toFun := D.kfun hU hσ0 hσ hδ I
  map_add' z w := by
    unfold kfun
    split_ifs
    · simp only [Pi.add_apply, Complex.add_re, Complex.add_im, add_smul, sum_add_distrib]
      abel
    · simp
  map_smul' c z := by
    unfold kfun
    split_ifs
    · simp only [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply,
        smul_sum, smul_add, mul_smul]
    · simp

theorem klin_ret {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2)
    {I : Idx} (hI : ¬ D.Retained I) : D.klin hU hσ0 hσ hδ I = 0 := by
  apply LinearMap.ext
  intro z
  show D.kfun hU hσ0 hσ hδ I z = 0
  unfold kfun
  rw [ite_eq_right hI]

theorem klin_ae (hL : 1 ≤ D.L) {Cb ε η σ₂ δ : ℝ} (hJ : JGood D Cb ε η σ₂) (hU : UGood D δ)
    (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) {I : Idx} (hI : D.Retained I)
    (z : Fin 2 → ℂ) :
    D.klin hU hσ0 hσ hδ I z =ᵐ[volume.restrict (Ioi 0)] ⇑(D.KI hU hσ0 hσ hδ I z) := by
  have hm := D.Jp_memLp hL hJ hI
  let JL : (Fin 2 → ℂ) →ₗ[ℝ] Sp constructionVarpi σ₂ :=
    { toFun := D.Jsp σ₂ I
      map_add' := D.Jsp_add hL hm
      map_smul' := D.Jsp_smul hL hm }
  let KL := (D.Kinv hU hσ0 hσ hδ : Sp constructionVarpi σ₂ →ₗ[ℝ] Sp constructionVarpi σ₂).comp JL
  have hKL : ∀ w, KL w = D.KI hU hσ0 hσ hδ I w := fun w => rfl
  set A0 := D.KI hU hσ0 hσ hδ I (Pi.single 0 1)
  set B0 := D.KI hU hσ0 hσ hδ I (Pi.single 0 Complex.I)
  set A1 := D.KI hU hσ0 hσ hδ I (Pi.single 1 1)
  set B1 := D.KI hU hσ0 hσ hδ I (Pi.single 1 Complex.I)
  have hsum : D.KI hU hσ0 hσ hδ I z =
      ((z 0).re • A0 + (z 0).im • B0) + ((z 1).re • A1 + (z 1).im • B1) := by
    conv_lhs => rw [← hKL, vec_decomp z]
    rw [map_sum, Fin.sum_univ_two, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rfl
  have e : D.klin hU hσ0 hσ hδ I z = ((z 0).re • ⇑A0 + (z 0).im • ⇑B0) +
      ((z 1).re • ⇑A1 + (z 1).im • ⇑B1) := by
    show D.kfun hU hσ0 hσ hδ I z = _
    unfold kfun
    rw [ite_eq_left hI, Fin.sum_univ_two]
  rw [e, hsum]
  filter_upwards [ae_sp (Lp.coeFn_add ((z 0).re • A0 + (z 0).im • B0) ((z 1).re • A1 + (z 1).im • B1)),
    coeFn_lin2 A0 B0 (z 0).re (z 0).im, coeFn_lin2 A1 B1 (z 1).re (z 1).im] with x h1 h2 h3
  simp only [Pi.add_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

end Data

end Selberg.Interpolation
