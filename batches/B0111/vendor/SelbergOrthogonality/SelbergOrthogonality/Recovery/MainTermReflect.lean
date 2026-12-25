module

public import SelbergOrthogonality.Recovery.MainTermLine
public import SelbergOrthogonality.Recovery.MainTermMellinInv

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg

theorem mainH_decay (h κ τ ς : ℝ) (hh : 0 < h) : ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5), ∀ t : ℝ,
      ‖mainH h κ τ (fun _ => 1) (signB ς) (line σ t)‖ ≤ C * (1 + |t|) ^ (-2 : ℝ) := by
  obtain ⟨CH, hCH, hH⟩ := mainH_norm_upper h κ τ ς hh
  obtain ⟨Cd, hCd, hd⟩ := exp_decay_le (a := π * h / 2) (p := h + κ - mainNu h τ) (by positivity)
  refine ⟨CH * Cd, by positivity, fun σ hσ t => ?_⟩
  refine (hH σ hσ t).trans ?_
  have := hd t
  rw [show π * h / 2 * |t| = π * h * |t| / 2 by ring] at this
  calc CH * (1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2))
      = CH * ((1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2))) := by ring
    _ ≤ CH * (Cd * (1 + |t|) ^ (-2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem mainH_line_continuous (h κ τ ς : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) :
    Continuous fun t : ℝ => mainH h κ τ (fun _ => 1) (signB ς) (line σ t) :=
  mainH_continuousOn.comp_continuous (continuous_line σ) (line_mem_mainStrip hσ)

theorem mainH_line_integrable (h κ τ ς : ℝ) (hh : 0 < h) {σ : ℝ}
    (hσ : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) :
    Integrable fun t : ℝ => mainH h κ τ (fun _ => 1) (signB ς) (line σ t) := by
  obtain ⟨C, _, hC⟩ := mainH_decay h κ τ ς hh
  exact integrable_of_line_bound (mainH_line_continuous h κ τ ς hσ) (hC σ hσ)

theorem mainH_mellinInv_shift (h κ τ ς : ℝ) (hh : 0 < h) {σ₁ σ₂ : ℝ}
    (h₁ : σ₁ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) (h₂ : σ₂ ∈ Icc (-(2 / 5) : ℝ) (7 / 5)) {y : ℝ}
    (hy : 0 < y) :
    mellinInv σ₁ (mainH h κ τ (fun _ => 1) (signB ς)) y =
      mellinInv σ₂ (mainH h κ τ (fun _ => 1) (signB ς)) y := by
  obtain ⟨C, hC, hdec⟩ := mainH_decay h κ τ ς hh
  have key : ∀ a b : ℝ, a ∈ Icc (-(2 / 5) : ℝ) (7 / 5) → b ∈ Icc (-(2 / 5) : ℝ) (7 / 5) → a ≤ b →
      mellinInv a (mainH h κ τ (fun _ => 1) (signB ς)) y =
        mellinInv b (mainH h κ τ (fun _ => 1) (signB ς)) y := by
    intro a b ha hb hab
    rw [mellinInv_line, mellinInv_line]
    congr 1
    refine shift_of_bound (F := fun s => mainH h κ τ (fun _ => 1) (signB ς) s * (y : ℂ) ^ (-s))
      (C := C * (y ^ (-(7 / 5) : ℝ) + y ^ (2 / 5 : ℝ))) hab ?_ ?_
    · intro s hs
      have hs' : s ∈ mainStrip := ⟨by linarith [hs.1, ha.1], by linarith [hs.2, hb.2]⟩
      exact ((mainH_differentiableAt h κ τ ς hs').mul
        ((differentiableAt_id.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))).differentiableWithinAt
    · intro σ hσ t
      have hσ' : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5) := ⟨by linarith [hσ.1, ha.1], by linarith [hσ.2, hb.2]⟩
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Complex.neg_re, line_re]
      have h1 := hdec σ hσ' t
      have h2 : y ^ (-σ) ≤ y ^ (-(7 / 5) : ℝ) + y ^ (2 / 5 : ℝ) :=
        rpow_le_add_of_exp_mem hy (by linarith [hσ'.2]) (by linarith [hσ'.1])
      calc ‖mainH h κ τ (fun _ => 1) (signB ς) (line σ t)‖ * y ^ (-σ)
          ≤ C * (1 + |t|) ^ (-2 : ℝ) * (y ^ (-(7 / 5) : ℝ) + y ^ (2 / 5 : ℝ)) := by gcongr
        _ = _ := by ring
  rcases le_total σ₁ σ₂ with h12 | h12
  · exact key σ₁ σ₂ h₁ h₂ h12
  · exact (key σ₂ σ₁ h₂ h₁ h12).symm

theorem cpow_neg_one_sub {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ (-(1 - s)) = ((y⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) ^ (-s) := by
  rw [cpow_ofReal_pos hy, cpow_ofReal_pos (inv_pos.mpr hy), Real.log_inv,
    show ((y⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log y : ℂ)) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hy],
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mainH_mellinInv_reflect {h κ τ ς : ℝ} (hh : 0 < h) (hς : ς = 1 ∨ ς = -1) {y : ℝ}
    (hy : 0 < y) :
    mellinInv (7 / 5) (mainH h κ τ (fun _ => 1) (signB ς)) y =
      (ς : ℂ) * ((y⁻¹ : ℝ) : ℂ) * mellinInv (7 / 5) (mainH h κ τ (fun _ => 1) (signB ς)) y⁻¹ := by
  rw [mainH_mellinInv_shift h κ τ ς hh (σ₁ := 7 / 5) (σ₂ := -(2 / 5)) ⟨by norm_num, le_rfl⟩
    ⟨le_rfl, by norm_num⟩ hy, mellinInv_line, mellinInv_line]
  conv_lhs => rw [← integral_neg_eq_self]
  rw [show ∀ A B : ℂ, (ς : ℂ) * ((y⁻¹ : ℝ) : ℂ) * (A * B) = A * ((ς : ℂ) * ((y⁻¹ : ℝ) : ℂ) * B) from
    fun A B => by ring, ← integral_const_mul ((ς : ℂ) * ((y⁻¹ : ℝ) : ℂ))]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only
  have hl : line (-(2 / 5)) (-t) = 1 - line (7 / 5) t := by
    apply Complex.ext <;> simp; norm_num
  rw [hl, mainH_reflect hς (line_mem_mainStrip ⟨by norm_num, le_rfl⟩ t), cpow_neg_one_sub hy]
  ring

theorem mainterm_pairing {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ : ℝ}
    (hτ : 0 ≤ τ) (ς : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s : ℂ, 0 < s.re → HasMellin (fun x => (Φ x : ℂ)) s (G s)) {y : ℝ} (hy : 0 < y) :
    ((∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ) =
      mellinInv (7 / 5) (mainH h κ τ (fun _ => 1) (signB ς)) y := by
  have hconv : MellinConvergent (fun x : ℝ => (Φ (x * y) : ℂ)) ((7 / 5 : ℝ) : ℂ) := by
    have h1 := (hΦ ((7 / 5 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; norm_num)).1
    have h2 := (MellinConvergent.comp_mul_left (f := fun x => (Φ x : ℂ)) (s := ((7 / 5 : ℝ) : ℂ))
      hy).mpr h1
    simpa only [mul_comm y] using h2
  rw [← integral_complex_ofReal]
  calc ∫ x in Ioi (0 : ℝ), ((mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ)
      = ∫ x in Ioi (0 : ℝ), (1 / (2 * π) : ℂ) * ((∫ t : ℝ,
          mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) * (x : ℂ) ^ (line (7 / 5) t - 1)) *
            (Φ (x * y) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [Complex.ofReal_mul, mainW_ofReal hG τ ς hx, mainWc_eq]
        ring
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) *
          mellin (fun x : ℝ => (Φ (x * y) : ℂ)) (line (7 / 5) t) := by
        rw [integral_const_mul, vertical_pairing (mainM_integrable hG hτ ς) hconv]
    _ = _ := by
        rw [mellinInv_line]
        congr 1
        · push_cast; ring
        congr 1
        ext t
        have hs : 0 < (line (7 / 5) t).re := by simp only [line_re]; norm_num
        have hm := mellin_comp_mul_right (fun x => (Φ x : ℂ)) (line (7 / 5) t) hy
        rw [hm, (hΦ _ hs).2, smul_eq_mul]
        have hG0 := hG.ne_zero _ hs
        unfold mainM
        field_simp

theorem mainterm_reflect {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hς : ς = 1 ∨ ς = -1) {Φ : ℝ → ℝ}
    (hΦ : ∀ s : ℂ, 0 < s.re → HasMellin (fun x => (Φ x : ℂ)) s (G s)) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) =
      ς * y⁻¹ * ∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y⁻¹) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mainterm_pairing hG hτ ς hΦ hy,
    mainterm_pairing hG hτ ς hΦ (inv_pos.mpr hy), mainH_mellinInv_reflect hG.h_pos hς hy]

theorem mainterm_mellin {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s : ℂ, 0 < s.re → HasMellin (fun x => (Φ x : ℂ)) s (G s)) {s : ℂ}
    (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (fun y => ((∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ)) s
      (mainH h κ τ (fun _ => 1) (signB ς) s) := by
  have hh := hG.h_pos
  have hσ : s.re ∈ Icc (-(2 / 5) : ℝ) (7 / 5) := ⟨by linarith, by linarith⟩
  have key := hasMellin_mellinInv (F := mainH h κ τ (fun _ => 1) (signB ς)) (a := -(2 / 5))
    (b := 7 / 5) (σ := s.re) (by linarith) (by linarith)
    (fun σ' hσ' => mainH_line_integrable h κ τ ς hh hσ')
    (fun σ' hσ' x hx => mainH_mellinInv_shift h κ τ ς hh hσ' hσ hx)
    (mainH_line_continuous h κ τ ς hσ) rfl
  have heq : EqOn (fun y => ((∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ))
      (mellinInv s.re (mainH h κ τ (fun _ => 1) (signB ς))) (Ioi 0) := by
    intro y hy
    simp only
    rw [mainterm_pairing hG hτ ς hΦ hy]
    exact mainH_mellinInv_shift h κ τ ς hh ⟨by norm_num, le_rfl⟩ hσ hy
  refine ⟨?_, ?_⟩
  · refine key.1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [heq hy]
  · rw [← key.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp only [heq hy]

end Selberg
