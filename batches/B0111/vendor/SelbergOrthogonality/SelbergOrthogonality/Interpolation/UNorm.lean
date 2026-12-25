module

public import SelbergOrthogonality.Interpolation.UBound
public import SelbergOrthogonality.Interpolation.ULevels
public import SelbergOrthogonality.ShortPrimes.Main

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Selberg.Interpolation

theorem ulevels_D : ∃ Cul : ℝ, 0 ≤ Cul ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ D : Data, L₀ ≤ D.L → ∀ a i : ℕ,
    ∑ _ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), mainLevels.len (D.bigP a) i ≤
      Cul * D.bigP a ^ lam i := by
  obtain ⟨C, hC, L₀, hL₀, h⟩ := ulevels_fin ShortPrimes.errPsi_le
    (fun _ _ h₁ h₂ => ShortPrimes.delta_meanSquare_le h₁ h₂)
  exact ⟨C, hC, L₀, hL₀, fun D hL a i => h D.L hL a i⟩

theorem ell_ge {d : ℕ} (hd : 5 ≤ d) : 2 + 4 / 1000 ≤ constructionEll d := by
  unfold constructionEll constructionVarpi
  have : (5 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem low_part {CR ℓ T σ Lr : ℝ} {u : ℝ → ℂ} (hCR : 0 ≤ CR) (hT : 0 ≤ T) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 4) (hL : 1 ≤ Lr)
    (hu : ∀ x, 0 < x → x < Lr → ‖u x‖ ≤ CR * Lr ^ (1 - ℓ) * x ^ (-constructionVarpi) * T) :
    ∫⁻ x in Ioo 0 Lr, ENNReal.ofReal (‖u x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (2 * CR * Lr ^ (2 - ℓ) * T) := by
  have hL0 : 0 < Lr := by linarith
  have hc : 0 ≤ CR * Lr ^ (1 - ℓ) * T := by positivity
  calc ∫⁻ x in Ioo 0 Lr, ENNReal.ofReal (‖u x‖ * x ^ (-σ))
      ≤ ∫⁻ x in Ioo 0 Lr, ENNReal.ofReal (CR * Lr ^ (1 - ℓ) * T) *
          ENNReal.ofReal (x ^ (-constructionVarpi - σ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        rw [← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        have hx0 : 0 < x := hx.1
        have e : x ^ (-constructionVarpi - σ) = x ^ (-constructionVarpi) * x ^ (-σ) := by
          rw [sub_eq_add_neg, rpow_add hx0]
        rw [e]
        have h1 := hu x hx0 hx.2
        have hs : 0 ≤ x ^ (-σ) := rpow_nonneg hx0.le _
        calc ‖u x‖ * x ^ (-σ) ≤ CR * Lr ^ (1 - ℓ) * x ^ (-constructionVarpi) * T * x ^ (-σ) :=
              mul_le_mul_of_nonneg_right h1 hs
          _ = _ := by ring
    _ = ENNReal.ofReal (CR * Lr ^ (1 - ℓ) * T) *
          ∫⁻ x in Ioo 0 Lr, ENNReal.ofReal (x ^ (-constructionVarpi - σ)) :=
        lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
    _ ≤ ENNReal.ofReal (CR * Lr ^ (1 - ℓ) * T) * ENNReal.ofReal (2 * Lr) := by
        gcongr
        exact lint_rpow_le (by unfold constructionVarpi; linarith)
          (by unfold constructionVarpi; linarith) hL
    _ = ENNReal.ofReal (2 * CR * Lr ^ (2 - ℓ) * T) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        rw [show (2 : ℝ) - ℓ = (1 - ℓ) + 1 by ring, rpow_add hL0, rpow_one]
        ring

namespace Data

variable (D : Data)

theorem high_series (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    {G Cul Cb η T : ℝ} (hG : 0 ≤ G) (hCul : 0 ≤ Cul) (hCb : 0 ≤ Cb) (hη : η < 4 / 1000) (hT : 0 ≤ T)
    (hE : ∀ I : Idx, D.Retained I → ∀ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      ‖D.E g y‖ ≤ G * D.X I ^ (-lam I.2.1 - 4 / 1000) * T)
    (hul : ∀ a i : ℕ, ∑ _ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), mainLevels.len (D.bigP a) i ≤
      Cul * D.bigP a ^ lam i)
    (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) :
    ∫⁻ x in Ici (D.L : ℝ), ∑' m : ℕ, ‖D.b m * D.E g (m * x)‖ₑ ≤
      ENNReal.ofReal (2 * Cb * (8 * Cul * G) * geom4 * zeta4 η * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T) := by
  obtain ⟨h, hh, hEh⟩ := D.E_rep hd hL hgm
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  have hbound : ∀ I : Idx, D.Retained I → ∀ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      ‖h y‖ ≤ G * D.bigP I.1 ^ (-lam I.2.1 - 4 / 1000) * T := by
    intro I hI y hy
    have hP0 : 0 < D.bigP I.1 := lt_of_lt_of_le hL0 (D.bigP_ge hL I.1)
    have hXP : D.bigP I.1 ≤ D.X I := mainLevels.left_ge hP0 I.2.1 I.2.2
    have hy0 : 0 < y := lt_of_lt_of_le hP0 (D.piece_bounds hL hI hy).1
    rw [← hEh y hy0]
    refine (hE I hI y hy).trans ?_
    have h1 : D.X I ^ (-lam I.2.1 - 4 / 1000) ≤ D.bigP I.1 ^ (-lam I.2.1 - 4 / 1000) :=
      rpow_le_rpow_of_nonpos hP0 hXP (by have := lam_nonneg I.2.1; linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hG) hT
  have hdy := fun a => D.dyadic_E hh hG hT hCul hL a hbound (hul a)
  have hK : 0 ≤ 8 * Cul * G := by positivity
  refine le_trans ?_ (D.high_bound hh hK hT hCb hη hL hdy hb)
  refine setLIntegral_mono' measurableSet_Ici fun x hx => ENNReal.tsum_le_tsum fun m => ?_
  rw [enorm_mul]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hx0 : 0 < x := lt_of_lt_of_le hL0 hx
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [hEh _ (mul_pos hm0 hx0)]

theorem U_pt_high {g : ℝ → ℂ} {x σ : ℝ} (hx : (D.L : ℝ) ≤ x) (hx1 : 1 ≤ x) (hσ : 0 ≤ σ) :
    ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) ≤ ∑' m : ℕ, ‖D.b m * D.E g (m * x)‖ₑ := by
  have h1 : x ^ (-σ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  calc ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) ≤ ENNReal.ofReal ‖D.U g x‖ :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) h1)
    _ = ‖D.U g x‖ₑ := by rw [ofReal_norm]
    _ ≤ _ := by
        unfold U
        rw [ite_eq_right (not_lt.mpr hx)]
        exact enorm_tsum_le_tsum_enorm

end Data

theorem U_small {d : ℕ} (hd : 5 ≤ d) {ε C1 C2 C3 Cb η : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) (hCb : 0 ≤ Cb) (hη : η < 4 / 1000)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ D : Data, D.d = d → L₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 → (∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) →
      ∀ g : ℝ → ℂ, IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0) →
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
        ∫⁻ x in Ici (D.L : ℝ), ∑' m : ℕ, ‖D.b m * D.E g (m * x)‖ₑ ≤
            ENNReal.ofReal (δ * testNorm constructionVarpi g) ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 4 →
            ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) ≤
              ENNReal.ofReal (δ * testNorm constructionVarpi g) := by
  obtain ⟨P₀, hP₀, hsup⟩ := manyerror_sup hC1 hC2 hC3 hε0 hε
  obtain ⟨Cul, hCul, L₁, -, hul⟩ := ulevels_D
  obtain ⟨CR, hCR, hR⟩ := recR_bound (d := d) (by omega)
  set G := errK C1 C2 C3 * geomS with hGd
  have hG : 0 ≤ G := mul_nonneg (errK_nonneg hC1 hC2 hC3) geomS_nonneg
  set cH := 2 * Cb * (8 * Cul * G) * geom4 * zeta4 η with hcHd
  have hcH : 0 ≤ cH := by
    have := geom4_nonneg
    have := zeta4_nonneg η
    positivity
  set c := 2 * CR + cH with hcd
  have hc : 0 ≤ c := by positivity
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(4 / 1000) : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 1000)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (c + 1) by positivity)))
  refine ⟨max (max ⌈P₀⌉₊ L₁) (max L₂ 1), le_max_of_le_right (le_max_right _ _),
    fun D hdD hL hadm h hb g hg hgm => ?_⟩
  have h1 : ⌈P₀⌉₊ ≤ D.L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h2 : L₁ ≤ D.L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h3 : L₂ ≤ D.L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have h4 : 1 ≤ D.L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLP : P₀ ≤ D.L := (Nat.le_ceil P₀).trans (by exact_mod_cast h1)
  have hLr : (1 : ℝ) ≤ D.L := by exact_mod_cast h4
  have hd3 : 3 ≤ D.d := by omega
  set T := testNorm constructionVarpi g with hTd
  have hT : 0 ≤ T := testNorm_nonneg g
  have hser := D.high_series hd3 h4 hgm hG hCul hCb hη hT
    (fun I hI y hy => hsup D hd3 hLP hadm h g hg hgm I hI y hy) (hul D h2) hb
  have hpow0 : 0 ≤ (D.L : ℝ) ^ (-(4 / 1000) : ℝ) := by positivity
  have hsmall : c * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) ≤ δ := by
    have := hL₂ D.L h3
    calc c * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) ≤ (c + 1) * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) := by nlinarith
      _ ≤ (c + 1) * (δ / (c + 1)) := mul_le_mul_of_nonneg_left this.le (by linarith)
      _ = δ := by field_simp
  have hLpow : (D.L : ℝ) ^ (2 - constructionEll d) ≤ (D.L : ℝ) ^ (-(4 / 1000) : ℝ) :=
    rpow_le_rpow_of_exponent_le hLr (by linarith [ell_ge hd])
  have hfin : cH * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T ≤ δ * T := by
    have : cH * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hT
  refine ⟨hser.trans (ENNReal.ofReal_le_ofReal hfin), fun σ hσ0 hσ => ?_⟩
  have hsub : Ioi (0 : ℝ) ⊆ Ioo 0 (D.L : ℝ) ∪ Ici (D.L : ℝ) := by
    intro x hx
    by_cases hxL : x < D.L
    · exact Or.inl ⟨hx, hxL⟩
    · exact Or.inr (not_lt.mp hxL)
  have hlow : ∀ x : ℝ, 0 < x → x < D.L → ‖D.U g x‖ ≤
      CR * (D.L : ℝ) ^ (1 - constructionEll d) * x ^ (-constructionVarpi) * T := by
    intro x hx hxL
    unfold Data.U
    rw [ite_eq_left hxL, norm_neg]
    unfold Data.R
    rw [hdD]
    exact hR D.L D.e h4 D.w h.w_norm g hg x hx
  have e1 : 2 * CR * (D.L : ℝ) ^ (2 - constructionEll d) * T ≤
      2 * CR * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T := by gcongr
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ))
      ≤ ∫⁻ x in Ioo 0 (D.L : ℝ) ∪ Ici (D.L : ℝ), ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Ioo 0 (D.L : ℝ), ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ))) +
          ∫⁻ x in Ici (D.L : ℝ), ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * CR * (D.L : ℝ) ^ (2 - constructionEll d) * T) +
          ENNReal.ofReal (cH * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T) :=
        add_le_add (low_part hCR.le hT hσ0 hσ hLr hlow)
          ((setLIntegral_mono' measurableSet_Ici fun x hx =>
            D.U_pt_high hx (hLr.trans hx) hσ0).trans hser)
    _ = ENNReal.ofReal (2 * CR * (D.L : ℝ) ^ (2 - constructionEll d) * T +
          cH * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (δ * T) := by
        apply ENNReal.ofReal_le_ofReal
        have e2 : c * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T ≤ δ * T := mul_le_mul_of_nonneg_right hsmall hT
        rw [hcd] at e2
        nlinarith

end Selberg.Interpolation
