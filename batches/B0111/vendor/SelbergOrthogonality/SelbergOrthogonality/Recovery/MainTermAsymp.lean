module

public import SelbergOrthogonality.Recovery.MainTermOsc

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

namespace Selberg

theorem oscF_abs_le {h τ c β x : ℝ} (hx : 0 < x) : |oscF h τ c β x| ≤ x ^ (-τ) := by
  have := oscFE_abs_le' (h := h) (τ := τ) (c := c) (β := β) (ε := 0) hx le_rfl
  simpa [oscFE] using this

theorem oscF_continuousAt {h τ c β x : ℝ} (hx : 0 < x) : ContinuousAt (oscF h τ c β) x := by
  have e : oscFE h τ c β 0 = oscF h τ c β := funext fun y => by simp [oscFE]
  have := oscFE_continuousAt (h := h) (τ := τ) (c := c) (β := β) (ε := 0) hx
  rwa [e] at this

theorem integrableOn_mul_lgauss {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {C q : ℝ}
    (hb : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * x ^ q) (a : ℝ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun x => f x * (lgauss a l x : ℂ)) (Ioi 0) := by
  have hint := ((lgauss_mellinConvergent a hl (((q + 1 : ℝ) : ℂ))).norm).const_mul C
  have hψ : ContinuousOn (fun x => (lgauss a l x : ℂ)) (Ioi 0) := fun x hx =>
    (lgauss_continuousAt a l hx).continuousWithinAt
  refine Integrable.mono' hint ((hf.mul hψ).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
  have hx' : (0 : ℝ) < x := hx
  rw [norm_mul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, add_sub_cancel_right]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x hx') (norm_nonneg _)

theorem mainterm_identity {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / (4 * h)) (hς : ς = 1 ∨ ς = -1) :
    ∃ K : ℝ, 0 < K ∧ ∃ Φ : ℝ → ℂ, Integrable Φ ∧ ∀ x : ℝ, 0 < x →
      mainWc G h κ τ (fun _ => 1) (signB ς) x = K * (oscF h τ cG (mainBeta h κ ς) x : ℂ) +
        ∫ t : ℝ, Φ t * (x : ℂ) ^ (line (1 - τ - 1 / (4 * h)) t - 1) := by
  obtain ⟨K, hK, CE, hCE⟩ := stepC hG hτ hτ' hς
  have hh : 0 < h := hG.h_pos
  have hc : 0 < cG := hG.c_pos
  have h4 : 1 / (4 * h) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hG.h_gt]
  have h4' : 0 < 1 / (4 * h) := by positivity
  set σ₁ := 1 - τ - 1 / (4 * h) with hσ₁
  set σV := τ + 1 / (4 * h) with hσV
  have hσ₁pos : 0 < σ₁ := by linarith
  have hσ₁le : σ₁ ≤ 7 / 5 := by linarith
  have hτσV : τ < σV := by linarith
  set β := mainBeta h κ ς with hβ
  set M := mainM G h κ τ (fun _ => 1) (signB ς) with hM
  set E : ℝ → ℂ := fun t => M (line σ₁ t) - K * oscMell h τ cG β (1 - line σ₁ t) with hE
  have hone : ∀ t : ℝ, 1 - line σ₁ t = line σV (-t) := fun t => by
    apply Complex.ext <;> simp [line, hσ₁, hσV]; ring
  have hone' : ∀ t : ℝ, line σ₁ (-t) = 1 - line σV t := fun t => by
    apply Complex.ext <;> simp [line, hσ₁, hσV]; ring
  have hosc_c : Continuous fun t : ℝ => oscMell h τ cG β (1 - line σ₁ t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine ContinuousAt.comp (g := oscMell h τ cG β) (oscMell_continuousAt hh ?_)
      (by unfold line; fun_prop)
    rw [hone]; simp [line]; linarith
  have hEc : Continuous E :=
    (mainM_line_continuous hG τ ς hσ₁pos hσ₁le).sub (continuous_const.mul hosc_c)
  have hEi : Integrable E :=
    ((integrable_one_add_abs_rpow (by norm_num : (-(5 / 4) : ℝ) < -1)).const_mul CE).mono'
      hEc.aestronglyMeasurable (ae_of_all _ hCE)
  set ΦE : ℝ → ℂ := fun t => ((1 / (2 * π) : ℝ) : ℂ) * E t with hΦE
  have hΦEi : Integrable ΦE := hEi.const_mul _
  refine ⟨K, hK, ΦE, hΦEi, ?_⟩
  set W := mainWc G h κ τ (fun _ => 1) (signB ς) with hW
  set R : ℝ → ℂ := fun x => ∫ t : ℝ, ΦE t * (x : ℂ) ^ (line σ₁ t - 1) with hR
  set D : ℝ → ℂ := fun x => W x - K * (oscF h τ cG β x : ℂ) - R x with hD
  obtain ⟨CW, hCW⟩ := mainterm_small G h κ τ ς
  have hWb : ∀ x : ℝ, 0 < x → ‖W x‖ ≤ CW * x ^ (2 / 5 : ℝ) := fun x hx => by
    rw [hW, ← mainW_ofReal hG τ ς hx, Complex.norm_real, Real.norm_eq_abs]; exact hCW x hx
  have hFb : ∀ x : ℝ, 0 < x → ‖(K : ℂ) * (oscF h τ cG β x : ℂ)‖ ≤ K * x ^ (-τ) := fun x hx => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hK.le,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (oscF_abs_le hx) hK.le
  set CR := ∫ t : ℝ, ‖ΦE t‖ with hCR
  have hRb : ∀ x : ℝ, 0 < x → ‖R x‖ ≤ CR * x ^ (σ₁ - 1) := fun x hx => by
    rw [mul_comm]; exact vertical_norm_le hx ΦE
  have hWc : ContinuousOn W (Ioi 0) := mainWc_continuousOn hG hτ ς
  have hFc : ContinuousOn (fun x => (K : ℂ) * (oscF h τ cG β x : ℂ)) (Ioi 0) := fun x hx =>
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (oscF_continuousAt hx))).continuousWithinAt
  have hRc : ContinuousOn R (Ioi 0) := vertical_continuousOn hΦEi
  have hDc : ContinuousOn D (Ioi 0) := (hWc.sub hFc).sub hRc
  have hDb : ∀ x : ℝ, 0 < x → ‖D x‖ ≤ (|CW| + K + |CR|) * (x ^ (1 : ℝ) + x ^ (-(1 : ℝ))) := by
    intro x hx
    have e1 : x ^ (2 / 5 : ℝ) ≤ x ^ (-(1 : ℝ)) + x ^ (1 : ℝ) :=
      rpow_le_add_of_exp_mem hx (by norm_num) (by norm_num)
    have e2 : x ^ (-τ) ≤ x ^ (-(1 : ℝ)) + x ^ (1 : ℝ) :=
      rpow_le_add_of_exp_mem hx (by linarith) (by linarith)
    have e3 : x ^ (σ₁ - 1) ≤ x ^ (-(1 : ℝ)) + x ^ (1 : ℝ) :=
      rpow_le_add_of_exp_mem hx (by linarith) (by linarith)
    have p1 : ‖W x‖ ≤ |CW| * (x ^ (1 : ℝ) + x ^ (-(1 : ℝ))) := by
      refine (hWb x hx).trans ?_
      have : 0 ≤ x ^ (2 / 5 : ℝ) := by positivity
      calc CW * x ^ (2 / 5 : ℝ) ≤ |CW| * x ^ (2 / 5 : ℝ) := by gcongr; exact le_abs_self _
        _ ≤ _ := by rw [add_comm (x ^ (1 : ℝ))]; gcongr
    have p2 : ‖(K : ℂ) * (oscF h τ cG β x : ℂ)‖ ≤ K * (x ^ (1 : ℝ) + x ^ (-(1 : ℝ))) := by
      refine (hFb x hx).trans ?_
      rw [add_comm (x ^ (1 : ℝ))]; gcongr
    have p3 : ‖R x‖ ≤ |CR| * (x ^ (1 : ℝ) + x ^ (-(1 : ℝ))) := by
      refine (hRb x hx).trans ?_
      have : 0 ≤ x ^ (σ₁ - 1) := by positivity
      calc CR * x ^ (σ₁ - 1) ≤ |CR| * x ^ (σ₁ - 1) := by gcongr; exact le_abs_self _
        _ ≤ _ := by rw [add_comm (x ^ (1 : ℝ))]; gcongr
    have hsub : ‖D x‖ ≤ ‖W x‖ + ‖(K : ℂ) * (oscF h τ cG β x : ℂ)‖ + ‖R x‖ := by
      have := norm_sub_le (W x - K * (oscF h τ cG β x : ℂ)) (R x)
      have := norm_sub_le (W x) (K * (oscF h τ cG β x : ℂ))
      simp only [hD]
      linarith
    linarith
  have hkey : ∀ a l : ℝ, 0 < l → ∫ x in Ioi 0, D x * (lgauss a l x : ℂ) = 0 := by
    intro a l hl
    set gM := lgaussMellin a l with hgM
    have hmel : mellin (fun x => (lgauss a l x : ℂ)) = gM := funext (lgauss_mellin a hl)
    have iW := integrableOn_mul_lgauss hWc hWb a hl
    have iF := integrableOn_mul_lgauss hFc hFb a hl
    have iR := integrableOn_mul_lgauss hRc hRb a hl
    set I7 := ∫ t : ℝ, M (line (7 / 5) t) * gM (line (7 / 5) t) with hI7
    set I1 := ∫ t : ℝ, M (line σ₁ t) * gM (line σ₁ t) with hI1
    set IO := ∫ t : ℝ, oscMell h τ cG β (line σV t) * gM (1 - line σV t) with hIO
    set IE := ∫ t : ℝ, E t * gM (line σ₁ t) with hIE
    have sW : ∫ x in Ioi 0, W x * (lgauss a l x : ℂ) = (1 / (2 * π) : ℂ) * I7 := by
      have hΦ7 : Integrable fun t : ℝ => (1 / (2 * π) : ℂ) * M (line (7 / 5) t) :=
        (mainM_integrable hG hτ ς).const_mul _
      have := vertical_pairing hΦ7 (lgauss_mellinConvergent a hl (((7 / 5 : ℝ)) : ℂ))
      rw [hmel] at this
      rw [hI7, ← integral_const_mul]
      simp_rw [← mul_assoc]
      rw [← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [hW]
      rw [mainWc_eq, ← integral_const_mul]
      simp_rw [mul_assoc]
      rfl
    have sF : ∫ x in Ioi 0, (K : ℂ) * (oscF h τ cG β x : ℂ) * (lgauss a l x : ℂ) =
        K * (((1 / (2 * π) : ℝ) : ℂ) * IO) := by
      have hp := oscF_pairing (β := β) hh hc hτσV a hl
      rw [← hgM] at hp
      have e1 : ((1 / (2 * π) : ℝ) : ℂ) * IO =
          ∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscF h τ cG β x : ℂ) := by
        rw [hp, hIO, ← integral_const_mul]
        congr 1
        ext t
        ring
      rw [e1, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    have sR : ∫ x in Ioi 0, R x * (lgauss a l x : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) * IE := by
      have := vertical_pairing hΦEi (lgauss_mellinConvergent a hl (σ₁ : ℂ))
      rw [hmel] at this
      rw [hR, this, hIE, ← integral_const_mul]
      congr 1
      ext t
      simp only [hΦE]
      ring
    have hshift : I1 = I7 := by
      obtain ⟨CM, hCM, hMb⟩ := mainM_bound hG τ ς hσ₁pos hσ₁le le_rfl
      obtain ⟨Cg, hCg, hgb⟩ := lgaussMellin_line_bound a hl (A := σ₁) (B := 7 / 5)
      obtain ⟨Cd, hCd, hd⟩ := exp_decay_le (a := 1) (p := h) one_pos
      have hS : IsOpen ({s : ℂ | 0 < s.re} ∩ mainStrip) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_mainStrip
      refine shift_of_bound (F := fun s => M s * gM s) (C := CM * Cg * Real.exp l * Cd) hσ₁le
        ?_ ?_
      · intro s hs
        have hs' : s ∈ {s : ℂ | 0 < s.re} ∩ mainStrip := by
          refine ⟨?_, ?_⟩
          · show 0 < s.re; linarith [hs.1]
          · simp only [mainStrip, mem_ofPred_eq]; constructor <;> linarith [hs.1, hs.2]
        exact (((mainM_differentiableOn hG τ ς).differentiableAt (hS.mem_nhds hs')).mul
          ((lgaussMellin_differentiable a l) s)).differentiableWithinAt
      · intro σ hσ t
        have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
        have m1 := hMb σ hσ t
        have m2 : (1 + |t|) ^ (h - mainNu h τ - h * σ) ≤ (1 + |t|) ^ h :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by
            unfold mainNu; have : 0 ≤ h * σ := by nlinarith [hσ.1]
            nlinarith)
        have g1 := hgb σ hσ t
        have g2 : Real.exp (-(t ^ 2 / (4 * l))) ≤ Real.exp l * Real.exp (-(1 * |t|)) := by
          have := gauss_le_exp_abs (c := 1 / (4 * l)) (by positivity) t
          rw [show 1 / (4 * (1 / (4 * l))) = l by field_simp,
            show 1 / (4 * l) * t ^ 2 = t ^ 2 / (4 * l) by ring, ← one_mul |t|] at this
          exact this
        have d1 := hd t
        show ‖M (line σ t) * gM (line σ t)‖ ≤ _
        rw [norm_mul]
        calc ‖M (line σ t)‖ * ‖gM (line σ t)‖
            ≤ (CM * (1 + |t|) ^ h) * (Cg * (Real.exp l * Real.exp (-(1 * |t|)))) := by
              refine mul_le_mul (m1.trans (by gcongr)) (g1.trans (by gcongr)) (norm_nonneg _)
                (by positivity)
          _ = CM * Cg * Real.exp l * ((1 + |t|) ^ h * Real.exp (-(1 * |t|))) := by ring
          _ ≤ CM * Cg * Real.exp l * (Cd * (1 + |t|) ^ (-2 : ℝ)) := by gcongr
          _ = _ := by ring
    have hgc : Continuous fun t : ℝ => gM (line σ₁ t) :=
      (lgaussMellin_differentiable a l).continuous.comp (continuous_line σ₁)
    obtain ⟨Cg', hCg', hgb'⟩ := lgaussMellin_line_bound a hl (A := σ₁) (B := σ₁)
    have iO : Integrable fun t : ℝ => oscMell h τ cG β (1 - line σ₁ t) * gM (line σ₁ t) := by
      set Kb := h * Real.Gamma (h * (σV - τ)) * (h * cG)⁻¹ ^ (h * (σV - τ))
      refine Integrable.mono' ((integrable_gauss_mul_exp_abs (c := 1 / (4 * l)) (by positivity)
        (π * h)).const_mul (Kb * Cg')) (hosc_c.mul hgc).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [norm_mul, hone, ← oscMellE_zero hh hc]
      have o1 := oscMellE_norm_le (β := β) (ε := 0) hh hc hτσV (-t)
      have g1 := hgb' σ₁ ⟨le_rfl, le_rfl⟩ t
      rw [abs_neg] at o1
      calc ‖oscMellE h τ cG β 0 (line σV (-t))‖ * ‖gM (line σ₁ t)‖
          ≤ (Kb * Real.exp (π * (h * |t|))) * (Cg' * Real.exp (-(t ^ 2 / (4 * l)))) :=
            mul_le_mul o1 g1 (norm_nonneg _) (by positivity)
        _ = _ := by ring_nf
    have iE : Integrable fun t : ℝ => E t * gM (line σ₁ t) := by
      refine Integrable.mono' (hEi.norm.mul_const Cg') (hEc.mul hgc).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [norm_mul]
      have g1 := hgb' σ₁ ⟨le_rfl, le_rfl⟩ t
      have : Real.exp (-(t ^ 2 / (4 * l))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]; positivity
      have g2 : ‖gM (line σ₁ t)‖ ≤ Cg' := g1.trans (by nlinarith)
      exact mul_le_mul_of_nonneg_left g2 (norm_nonneg _)
    have hsplit : I1 = K * IO + IE := by
      have h1 : I1 = ∫ t : ℝ, ((K : ℂ) * (oscMell h τ cG β (1 - line σ₁ t) * gM (line σ₁ t)) +
          E t * gM (line σ₁ t)) := by
        rw [hI1]
        congr 1
        ext t
        simp only [hE]
        ring
      rw [h1, integral_add (iO.const_mul _) iE, integral_const_mul]
      congr 2
      rw [hIO, ← integral_neg_eq_self]
      congr 1
      ext t
      rw [hone, neg_neg, ← hone']
    have hDsplit : ∫ x in Ioi 0, D x * (lgauss a l x : ℂ) =
        (∫ x in Ioi 0, W x * (lgauss a l x : ℂ)) -
          (∫ x in Ioi 0, (K : ℂ) * (oscF h τ cG β x : ℂ) * (lgauss a l x : ℂ)) -
          ∫ x in Ioi 0, R x * (lgauss a l x : ℂ) := by
      have iWF : IntegrableOn (fun x => W x * (lgauss a l x : ℂ) -
          (K : ℂ) * (oscF h τ cG β x : ℂ) * (lgauss a l x : ℂ)) (Ioi 0) := iW.sub iF
      rw [← integral_sub iW iF, ← integral_sub iWF iR]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [hD]
      ring
    rw [hDsplit, sW, sF, sR, ← hshift, hsplit]
    push_cast
    ring
  intro x hx
  have h0 := eq_zero_of_lgauss hDc hDb hkey hx
  simp only [hD] at h0
  linear_combination h0

theorem mainterm_asymptotic {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / (4 * h)) (hς : ς = 1 ∨ ς = -1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |mainW G h κ τ ς x - c * x ^ (-τ) * Real.cos (h * cG * x ^ h⁻¹ - mainBeta h κ ς)| ≤
        C * x ^ (-τ - 1 / (4 * h)) := by
  obtain ⟨K, hK, Φ, _, hid⟩ := mainterm_identity hG hτ hτ' hς
  refine ⟨K, hK, ∫ t : ℝ, ‖Φ t‖, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 := hid x hx0
  rw [← mainW_ofReal hG τ ς hx0] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h2
  rw [h2, oscF, ← mul_assoc, add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((vertical_norm_le hx0 Φ).trans_eq ?_)
  rw [show 1 - τ - 1 / (4 * h) - 1 = -τ - 1 / (4 * h) by ring]
  ring

theorem mainterm_large {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / (4 * h)) (hς : ς = 1 ∨ ς = -1) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |mainW G h κ τ ς x| ≤ C * x ^ (-τ) := by
  obtain ⟨c, hc, C, hC⟩ := mainterm_asymptotic hG hτ hτ' hς
  have hh : 0 < h := hG.h_pos
  refine ⟨c + |C|, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 := hC x hx
  have h4h : 0 < 1 / (4 * h) := by positivity
  have h2 : x ^ (-τ - 1 / (4 * h)) ≤ x ^ (-τ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h3 : |c * x ^ (-τ) * Real.cos (h * cG * x ^ h⁻¹ - mainBeta h κ ς)| ≤ c * x ^ (-τ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := Real.abs_cos_le_one (h * cG * x ^ h⁻¹ - mainBeta h κ ς)
    have : 0 < c * x ^ (-τ) := by positivity
    nlinarith
  have h4 : C * x ^ (-τ - 1 / (4 * h)) ≤ |C| * x ^ (-τ) := by
    calc C * x ^ (-τ - 1 / (4 * h)) ≤ |C| * x ^ (-τ - 1 / (4 * h)) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * x ^ (-τ) := by gcongr
  have h5 := abs_sub_abs_le_abs_sub (mainW G h κ τ ς x)
    (c * x ^ (-τ) * Real.cos (h * cG * x ^ h⁻¹ - mainBeta h κ ς))
  linarith

end Selberg
