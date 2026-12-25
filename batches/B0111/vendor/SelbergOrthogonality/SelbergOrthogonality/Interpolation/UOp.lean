module

public import SelbergDefinitions.Interpolation.UOp
public import SelbergOrthogonality.Interpolation.UNorm
public import SelbergOrthogonality.Interpolation.JNorm

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Selberg.Interpolation

theorem ugood_exists {d : ℕ} (hd : 5 ≤ d) {ε C1 C2 C3 Cb η : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) (hCb : 0 ≤ Cb) (hη : η < 4 / 1000)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ D : Data, D.d = d → L₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 → (∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) → UGood D δ := by
  obtain ⟨L₁, hL₁, hU⟩ := U_small hd hC1 hC2 hC3 hε0 hε hCb hη hδ
  obtain ⟨P₀, -, KE, -, hE⟩ := E_hyp (d := d) (by omega) hC1 hC2 hC3 hε0 hε
  refine ⟨max L₁ ⌈P₀⌉₊, fun D hdD hL hadm h hb => ?_⟩
  have h1 : L₁ ≤ D.L := (le_max_left _ _).trans hL
  have h2 : P₀ ≤ D.L := (Nat.le_ceil P₀).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  exact ⟨by omega, hL₁.trans h1, hδ.le, fun g hg hgm => (hE D hdD h2 hadm h g hg hgm).1,
    fun g hg hgm => (hU D hdD h1 hadm h hb g hg hgm).1,
    fun g hg hgm => (hU D hdD h1 hadm h hb g hg hgm).2⟩

theorem ae_sp {a b : ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[spM a b] g) : f =ᵐ[volume.restrict (Ioi 0)] g := by
  rwa [EventuallyEq, spM_ae] at h

theorem tn_of_lint {u : ℝ → ℂ} {σ B : ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hB0 : 0 ≤ B) (h : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * x ^ (-σ)) ≤ ENNReal.ofReal B) :
    IntegrableOn (fun x => ‖u x‖ * x ^ (-σ)) (Ioi 0) ∧ testNorm σ u ≤ B :=
  integrableOn_of_lint (hu.norm.mul (measurable_id.pow_const _).aestronglyMeasurable)
    (fun _ hx => mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt hx) _)) hB0 h

theorem tn_congr {σ : ℝ} {u v : ℝ → ℂ} (h : u =ᵐ[volume.restrict (Ioi 0)] v) :
    testNorm σ u = testNorm σ v := by
  unfold testNorm
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem tn_add_ae {σ : ℝ} {u v w : ℝ → ℂ} (h : u =ᵐ[volume.restrict (Ioi 0)] v + w)
    (hv : IntegrableOn (fun x => ‖v x‖ * x ^ (-σ)) (Ioi 0))
    (hw : IntegrableOn (fun x => ‖w x‖ * x ^ (-σ)) (Ioi 0))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0))) :
    testNorm σ u ≤ testNorm σ v + testNorm σ w := by
  unfold testNorm
  rw [← integral_add hv hw]
  refine integral_mono_ae ?_ (hv.add hw) ?_
  · refine (hv.add hw).mono' (hu.norm.mul (measurable_id.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have hp : 0 ≤ (x : ℝ) ^ (-σ) := rpow_nonneg (le_of_lt hx0) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hp), hx, Pi.add_apply]
    show ‖v x + w x‖ * x ^ (-σ) ≤ ‖v x‖ * x ^ (-σ) + ‖w x‖ * x ^ (-σ)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hp
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have hp : 0 ≤ (x : ℝ) ^ (-σ) := rpow_nonneg (le_of_lt hx0) _
    rw [hx, Pi.add_apply]
    show ‖v x + w x‖ * x ^ (-σ) ≤ ‖v x‖ * x ^ (-σ) + ‖w x‖ * x ^ (-σ)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hp

namespace Data

variable (D : Data)

theorem U_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) : D.U f = D.U g := by
  funext x
  unfold U
  rw [D.R_congr h, D.E_congr h]

theorem U_summ_ae {δ : ℝ} (hU : UGood D δ) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), (D.L : ℝ) ≤ x →
      Summable fun m : ℕ => D.b m * D.E g (m * x) := by
  obtain ⟨h, hh, hEh⟩ := D.E_rep hU.hd hU.hL hgm
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hU.hL
  set F : ℝ → ℝ≥0∞ := fun x => ∑' m : ℕ, ‖D.b m‖ₑ * ‖h (m * x)‖ₑ with hFd
  have hF : Measurable F := Measurable.tsum fun m =>
    ((hh.comp (measurable_const_mul (m : ℝ))).enorm).const_mul _
  have heq : ∀ x : ℝ, (D.L : ℝ) ≤ x → ∑' m : ℕ, ‖D.b m * D.E g (m * x)‖ₑ = F x := by
    intro x hx
    refine tsum_congr fun m => ?_
    rw [enorm_mul]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [hEh _ (mul_pos hm0 (lt_of_lt_of_le hL0 hx))]
  have hint : ∫⁻ x in Ici (D.L : ℝ), F x ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq ?_).trans (hU.ser g hg hgm))
    exact (setLIntegral_congr_fun measurableSet_Ici fun x hx => (heq x hx).symm)
  have h1 := ae_lt_top hF hint
  rw [ae_restrict_iff' measurableSet_Ici] at h1
  filter_upwards [ae_restrict_of_ae h1] with x hx hxL
  refine Summable.of_enorm ?_
  rw [heq x hxL]
  exact (hx hxL).ne

theorem U_add_ae {δ : ℝ} (hU : UGood D δ) {g h : ℝ → ℂ}
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hh : IntegrableOn (fun t => ‖h t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hhm : AEStronglyMeasurable h (volume.restrict (Ioi 0))) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), D.U (g + h) x = D.U g x + D.U h x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, D.U_summ_ae hU hg hgm, D.U_summ_ae hU hh hhm]
    with x hx hsg hsh
  unfold U
  split_ifs with hxL
  · rw [D.R_add hU.hd hU.hL hg hgm hh hhm hx, neg_add]
  · push Not at hxL
    rw [← (hsg hxL).tsum_add (hsh hxL)]
    refine tsum_congr fun m => ?_
    rw [D.E_add hU.hd hU.hL hg hgm hh hhm (hU.summ g hg hgm) (hU.summ h hh hhm), mul_add]

theorem U_smul {δ : ℝ} (hU : UGood D δ) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) (c : ℝ) (x : ℝ) :
    D.U (c • g) x = c • D.U g x := by
  unfold U
  split_ifs
  · rw [D.R_smul, smul_neg]
  · simp_rw [D.E_smul hU.hd hU.hL hg hgm (hU.summ g hg hgm) c]
    rw [Complex.real_smul, ← tsum_mul_left]
    exact tsum_congr fun m => by rw [Complex.real_smul]; ring

theorem U_aesm {δ : ℝ} (hU : UGood D δ) {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (D.U g) (volume.restrict (Ioi 0)) := by
  obtain ⟨h, hh, heq⟩ := D.U_rep hU.hd hU.hL hgm
  exact aesm_of_eqOn hh heq

theorem U_tn {δ : ℝ} (hU : UGood D δ) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 4) :
    IntegrableOn (fun x => ‖D.U g x‖ * x ^ (-σ)) (Ioi 0) ∧
      testNorm σ (D.U g) ≤ δ * testNorm constructionVarpi g :=
  tn_of_lint (D.U_aesm hU hgm) (mul_nonneg hU.hδ (testNorm_nonneg g)) (hU.low g hg hgm σ hσ0 hσ)

theorem U_lint_wt {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * wt constructionVarpi σ₂ x) ≤
      ENNReal.ofReal (2 * δ * testNorm constructionVarpi g) := by
  have hUm := D.U_aesm hU hgm
  have hA : AEMeasurable (fun x => ENNReal.ofReal (‖D.U g x‖ * x ^ (-constructionVarpi)))
      (volume.restrict (Ioi 0)) :=
    (hUm.norm.mul (measurable_id.pow_const _).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hvp : (0 : ℝ) ≤ constructionVarpi := by unfold constructionVarpi; norm_num
  have hvp4 : constructionVarpi ≤ 1 / 4 := by unfold constructionVarpi; norm_num
  have hT := mul_nonneg hU.hδ (testNorm_nonneg g)
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * wt constructionVarpi σ₂ x)
      ≤ ∫⁻ x in Ioi 0, (ENNReal.ofReal (‖D.U g x‖ * x ^ (-constructionVarpi)) +
          ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ₂))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx => le_of_eq ?_
        have hx0 : (0 : ℝ) < x := hx
        unfold wt
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (rpow_nonneg hx0.le _))
          (mul_nonneg (norm_nonneg _) (rpow_nonneg hx0.le _))]
    _ = (∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * x ^ (-constructionVarpi))) +
          ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ₂)) := lintegral_add_left' hA _
    _ ≤ ENNReal.ofReal (δ * testNorm constructionVarpi g) +
          ENNReal.ofReal (δ * testNorm constructionVarpi g) :=
        add_le_add (hU.low g hg hgm _ hvp hvp4) (hU.low g hg hgm _ hσ0 hσ)
    _ = ENNReal.ofReal (2 * δ * testNorm constructionVarpi g) := by
        rw [← ENNReal.ofReal_add hT hT]
        ring_nf

theorem U_memLp {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (g : Sp constructionVarpi σ₂) : MemLp (D.U g) 1 (spM constructionVarpi σ₂) :=
  memLp_of_bound (D.U_aesm hU (sp_aesm g)) (D.U_lint_wt hU hσ0 hσ (sp_int_a g) (sp_aesm g))

theorem Ufun_ae {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (g : Sp constructionVarpi σ₂) :
    (D.Ufun σ₂ g : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] D.U g := by
  have hm := D.U_memLp hU hσ0 hσ g
  unfold Ufun
  rw [dite_eq_left hm]
  exact ae_sp hm.coeFn_toLp

theorem Ufun_norm {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (g : Sp constructionVarpi σ₂) : ‖D.Ufun σ₂ g‖ ≤ 2 * δ * ‖g‖ := by
  have hm := D.U_memLp hU hσ0 hσ g
  unfold Ufun
  rw [dite_eq_left hm]
  have h1 := norm_toLp_le (D.U_aesm hU (sp_aesm g)) (D.U_lint_wt hU hσ0 hσ (sp_int_a g) (sp_aesm g))
    (by have := hU.hδ; have := testNorm_nonneg (g : ℝ → ℂ); positivity)
  refine h1.trans ?_
  have := testNorm_le_sp_a g
  have := hU.hδ
  nlinarith

theorem Ufun_add {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (g h : Sp constructionVarpi σ₂) : D.Ufun σ₂ (g + h) = D.Ufun σ₂ g + D.Ufun σ₂ h := by
  apply Lp.ext
  rw [EventuallyEq, spM_ae]
  have e1 : D.U (⇑(g + h)) = D.U (⇑g + ⇑h) := D.U_congr (ae_sp (Lp.coeFn_add g h))
  filter_upwards [D.Ufun_ae hU hσ0 hσ (g + h), D.Ufun_ae hU hσ0 hσ g, D.Ufun_ae hU hσ0 hσ h,
    ae_sp (Lp.coeFn_add (D.Ufun σ₂ g) (D.Ufun σ₂ h)),
    D.U_add_ae hU (sp_int_a g) (sp_aesm g) (sp_int_a h) (sp_aesm h)] with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3, e1, h5]

theorem Ufun_smul {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (c : ℝ)
    (g : Sp constructionVarpi σ₂) : D.Ufun σ₂ (c • g) = c • D.Ufun σ₂ g := by
  apply Lp.ext
  rw [EventuallyEq, spM_ae]
  have e1 : D.U (⇑(c • g)) = D.U (c • ⇑g) := D.U_congr (ae_sp (Lp.coeFn_smul c g))
  filter_upwards [D.Ufun_ae hU hσ0 hσ (c • g), D.Ufun_ae hU hσ0 hσ g,
    ae_sp (Lp.coeFn_smul c (D.Ufun σ₂ g))] with x h1 h2 h3
  rw [h3, Pi.smul_apply, h1, h2, e1, D.U_smul hU (sp_int_a g) (sp_aesm g)]

def Ulin {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) :
    Sp constructionVarpi σ₂ →ₗ[ℝ] Sp constructionVarpi σ₂ where
  toFun := D.Ufun σ₂
  map_add' := D.Ufun_add hU hσ0 hσ
  map_smul' := D.Ufun_smul hU hσ0 hσ

def Uop {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) :
    Sp constructionVarpi σ₂ →L[ℝ] Sp constructionVarpi σ₂ :=
  (D.Ulin hU hσ0 hσ).mkContinuous (2 * δ) (D.Ufun_norm hU hσ0 hσ)

theorem Uop_apply {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (g : Sp constructionVarpi σ₂) : D.Uop hU hσ0 hσ g = D.Ufun σ₂ g := rfl

theorem Uop_norm {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) :
    ‖D.Uop hU hσ0 hσ‖ ≤ 2 * δ :=
  LinearMap.mkContinuous_norm_le _ (by have := hU.hδ; positivity) _

end Data

end Selberg.Interpolation
