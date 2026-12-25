module

public import SelbergOrthogonality.Recovery.MainTermLine
public import SelbergOrthogonality.Recovery.MainTermInstances
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def oscMell (h τ c β : ℝ) (z : ℂ) : ℂ :=
  h * Complex.Gamma (h * (z - τ)) * Complex.exp (-(h * (z - τ)) * Real.log (h * c)) *
    Complex.cos (π * (h * (z - τ)) / 2 - β)

theorem exp_neg_le_inv {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (x + 1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)

theorem one_add_ne_zero_of_norm {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1 / 2) : 1 + ρ ≠ 0 := by
  intro h0
  have : ρ = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at hρ
  norm_num at hρ

theorem zStar_log {σ T : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hT : 16 ≤ T) :
    ‖Complex.log (zStar (line σ T)) - ((2 * Real.log T : ℝ) : ℂ)‖ ≤ 12 / T := by
  have hT0 : 0 < T := by linarith
  set ρ : ℂ := (((σ + 2) * (3 - σ) / T ^ 2 : ℝ) : ℂ) + (((1 - 2 * σ) / T : ℝ) : ℂ) * Complex.I
    with hρ
  have hz : zStar (line σ T) = ((T ^ 2 : ℝ) : ℂ) * (1 + ρ) := by
    have : ((T ^ 2 : ℝ) : ℂ) * (1 + ρ) = ((T ^ 2 + (σ + 2) * (3 - σ) : ℝ) : ℂ) +
        ((T * (1 - 2 * σ) : ℝ) : ℂ) * Complex.I := by
      have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      rw [hρ]; push_cast; field_simp; ring
    rw [this]
    apply Complex.ext <;> simp [zStar, line, Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  have hρn : ‖ρ‖ ≤ 8 / T := by
    have h1 : ‖(((σ + 2) * (3 - σ) / T ^ 2 : ℝ) : ℂ)‖ ≤ 7 / T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := hσ.1; have : 0 ≤ 3 - σ := by linarith [hσ.2]
        positivity), div_le_div_iff₀ (by positivity) hT0]
      have h7 : (σ + 2) * (3 - σ) ≤ 7 := by nlinarith [hσ.1, hσ.2]
      nlinarith [mul_le_mul_of_nonneg_right h7 hT0.le]
    have h2 : ‖(((1 - 2 * σ) / T : ℝ) : ℂ) * Complex.I‖ ≤ 1 / T := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hT0]
      gcongr
      rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    calc ‖ρ‖ ≤ _ := norm_add_le _ _
      _ ≤ 7 / T + 1 / T := add_le_add h1 h2
      _ = 8 / T := by ring
  have hρ2 : ‖ρ‖ ≤ 1 / 2 := hρn.trans (by rw [div_le_iff₀ hT0]; linarith)
  rw [hz, Complex.log_ofReal_mul (by positivity) (one_add_ne_zero_of_norm hρ2), Real.log_pow]
  push_cast
  rw [add_sub_cancel_left]
  calc _ ≤ 3 / 2 * ‖ρ‖ := Complex.norm_log_one_add_half_le_self hρ2
    _ ≤ 3 / 2 * (8 / T) := by gcongr
    _ = 12 / T := by ring

theorem cosBase_log {σ T : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hT : 16 ≤ T) :
    ‖Complex.log (cosBase (line σ T)) -
      (((π * T / 2 : ℝ) : ℂ) - ((π * (σ - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / T := by
  have hT0 : 0 < T := by linarith
  set L₀ : ℂ := ((π * T / 2 : ℝ) : ℂ) - ((π * (σ - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I with hL₀
  set η : ℂ := Complex.exp (-2 * L₀) with hη
  have hηn : ‖η‖ ≤ 1 / T := by
    rw [hη, Complex.norm_exp]
    have : (-2 * L₀).re = -(π * T) := by simp [hL₀]; ring
    rw [this]
    refine (exp_neg_le_inv (by positivity)).trans ?_
    exact one_div_le_one_div_of_le hT0 (by nlinarith [Real.pi_gt_three])
  have hη2 : ‖η‖ ≤ 1 / 2 := hηn.trans (by rw [div_le_iff₀ hT0]; linarith)
  have hcos : cosBase (line σ T) = Complex.exp L₀ * (1 + η) := by
    have hζ : (π * (line σ T - 1 / 2) / 2 : ℂ) * Complex.I = -L₀ := by
      apply Complex.ext <;> simp [line, hL₀]
    rw [cosBase, Complex.two_cos, hζ, neg_mul, hζ, neg_neg, hη, mul_add, mul_one,
      ← Complex.exp_add, show L₀ + -2 * L₀ = -L₀ by ring]
    ring
  set δ := Complex.log (1 + η) with hδ
  have hδn : ‖δ‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self hη2
  have hexp : Complex.exp δ = 1 + η := Complex.exp_log (one_add_ne_zero_of_norm hη2)
  have himδ : |δ.im| ≤ 3 / 4 := (Complex.abs_im_le_norm δ).trans (by linarith)
  have hL₀im : L₀.im = -(π * (σ - 1 / 2) / 2) := by simp [hL₀]
  have hlog : Complex.log (cosBase (line σ T)) = L₀ + δ := by
    rw [hcos, ← hexp, ← Complex.exp_add]
    apply Complex.log_exp
    · rw [Complex.add_im, hL₀im]
      have := (abs_le.mp himδ).1
      nlinarith [hσ.1, hσ.2, Real.pi_gt_three]
    · rw [Complex.add_im, hL₀im]
      have := (abs_le.mp himδ).2
      nlinarith [hσ.1, hσ.2, Real.pi_gt_three]
  rw [hlog, add_sub_cancel_left]
  calc ‖δ‖ ≤ 3 / 2 * ‖η‖ := hδn
    _ ≤ 3 / 2 * (1 / T) := by gcongr
    _ = (3 / 2) / T := by ring
    _ ≤ 2 / T := by gcongr; norm_num

theorem signB_exp {ς σ T : ℝ} (hς : ς = 1 ∨ ς = -1) (hT : 16 ≤ T) :
    ∃ δ : ℂ, ‖δ‖ ≤ 6 / T ∧
      signB ς (line σ T) = Complex.exp (((π * (1 - ς) / 4 : ℝ) : ℂ) * Complex.I + δ) := by
  have hT0 : 0 < T := by linarith
  rcases hς with rfl | rfl
  · refine ⟨0, by simp; positivity, ?_⟩
    simp [signB]
  · set ξ : ℂ := line σ T - 1 / 2 with hξ
    set E := Complex.exp (ξ * Complex.I) with hE
    set q : ℂ := E ^ 2 with hq
    have hqn : ‖q‖ ≤ 1 / (2 * T + 1) := by
      rw [hq, norm_pow, hE, Complex.norm_exp, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (ξ * Complex.I).re = -(2 * T) := by simp [hξ, line]
      rw [this]
      exact exp_neg_le_inv (by positivity)
    have hq8 : ‖q‖ ≤ 1 / 8 := hqn.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have hq1 : 1 + q ≠ 0 := one_add_ne_zero_of_norm (hq8.trans (by norm_num))
    set ρ : ℂ := -2 * q / (1 + q) with hρ
    have h1q : 1 - ‖q‖ ≤ ‖1 + q‖ := by
      have := norm_sub_norm_le (1 + q) (-q)
      simp only [sub_neg_eq_add, norm_neg] at this
      have h2 := norm_add_le (1 + q) (-q)
      simp only [add_neg_cancel_right, norm_neg, norm_one] at h2
      linarith
    have hρn : ‖ρ‖ ≤ 4 * ‖q‖ := by
      rw [hρ, norm_div, norm_mul, norm_neg, Complex.norm_two, div_le_iff₀ (by
        have := norm_nonneg q; linarith [h1q] : (0 : ℝ) < ‖1 + q‖)]
      nlinarith [norm_nonneg q]
    have hρ2 : ‖ρ‖ ≤ 1 / 2 := hρn.trans (by linarith)
    have htan : Complex.tan ξ = Complex.I * (1 + ρ) := by
      rw [Complex.tan_eq_sin_div_cos]
      have hs : Complex.sin ξ = (E⁻¹ - E) * Complex.I / 2 := by
        rw [eq_div_iff (two_ne_zero), mul_comm, Complex.two_sin, hE, ← Complex.exp_neg, neg_mul]
      have hc : Complex.cos ξ = (E + E⁻¹) / 2 := by
        rw [eq_div_iff (two_ne_zero), mul_comm, Complex.two_cos, hE, ← Complex.exp_neg, neg_mul]
      have hEE : E + E⁻¹ ≠ 0 := by
        intro h0
        apply hq1
        rw [hq]
        field_simp at h0
        linear_combination h0
      have hq1' : 1 + E ^ 2 ≠ 0 := hq1
      rw [hs, hc, hρ, hq]
      field_simp
      have hinv : (1 + E ^ 2)⁻¹ * (1 + E ^ 2) = 1 := inv_mul_cancel₀ hq1'
      linear_combination (1 - E ^ 2) * hinv
    refine ⟨Complex.log (1 + ρ), ?_, ?_⟩
    · calc ‖Complex.log (1 + ρ)‖ ≤ 3 / 2 * ‖ρ‖ := Complex.norm_log_one_add_half_le_self hρ2
        _ ≤ 3 / 2 * (4 * (1 / (2 * T + 1))) := by gcongr; exact hρn.trans (by gcongr)
        _ = 6 / (2 * T + 1) := by ring
        _ ≤ 6 / T := by gcongr; linarith
    · have hsign : signB (-1) (line σ T) = Complex.tan ξ := by
        simp [signB, hξ]; norm_num
      rw [hsign, htan, Complex.exp_add, Complex.exp_log (one_add_ne_zero_of_norm hρ2)]
      congr 1
      rw [show ((π * (1 - -1) / 4 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]

theorem cos_factor (θ : ℂ) :
    Complex.cos θ = 1 / 2 * Complex.exp (Complex.I * θ) *
      (1 + Complex.exp (-2 * (Complex.I * θ))) := by
  have h2 := Complex.two_cos θ
  have h3 : Complex.exp (Complex.I * θ) * Complex.exp (-2 * (Complex.I * θ)) =
      Complex.exp (-θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h4 : Complex.exp (Complex.I * θ) = Complex.exp (θ * Complex.I) := by rw [mul_comm]
  linear_combination h2 / 2 - h3 / 2 - h4 / 2

theorem exp_sub_mul_bound {e₁ e₂ η : ℂ} (h₁ : ‖e₁‖ ≤ 1) (h₂ : ‖e₂‖ ≤ 1) :
    ‖Complex.exp e₁ - Complex.exp e₂ * (1 + η)‖ ≤ 2 * ‖e₁‖ + 2 * ‖e₂‖ + 3 * ‖η‖ := by
  have hb : ‖Complex.exp e₂‖ ≤ 3 := by
    rw [Complex.norm_exp]
    calc Real.exp e₂.re ≤ Real.exp 1 := Real.exp_le_exp.mpr ((Complex.re_le_norm e₂).trans h₂)
      _ ≤ 3 := Real.exp_one_lt_three.le
  have : Complex.exp e₁ - Complex.exp e₂ * (1 + η) =
      (Complex.exp e₁ - 1) - (Complex.exp e₂ - 1) - Complex.exp e₂ * η := by ring
  rw [this]
  calc _ ≤ ‖Complex.exp e₁ - 1‖ + ‖Complex.exp e₂ - 1‖ + ‖Complex.exp e₂ * η‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 2 * ‖e₁‖ + 2 * ‖e₂‖ + 3 * ‖η‖ := by
        rw [norm_mul]
        gcongr
        · exact Complex.norm_exp_sub_one_le h₁
        · exact Complex.norm_exp_sub_one_le h₂

theorem exp_quot (A B C D k : ℂ) (hk : k ≠ 0) :
    Complex.exp A / Complex.exp B * 1 * Complex.exp C / (k * Complex.exp D) =
      Complex.exp (A - B + C - D) / k := by
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sub]
  field_simp

theorem stepC_large {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / (4 * h)) (hς : ς = 1 ∨ ς = -1) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₁ C : ℝ, 16 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      ‖mainM G h κ τ (fun _ => 1) (signB ς) (line (1 - τ - 1 / (4 * h)) T) -
        K * oscMell h τ cG (mainBeta h κ ς) (line (τ + 1 / (4 * h)) (-T))‖ ≤
          C * T ^ (-(5 / 4) : ℝ) := by
  have hh : 0 < h := hG.h_pos
  have hh1 : 1 < h := by linarith [hG.h_gt]
  have hc : 0 < cG := hG.c_pos
  have h4 : 1 / (4 * h) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hG.h_gt]
  have h4' : 0 < 1 / (4 * h) := by positivity
  have hh4 : h * (1 / (4 * h)) = 1 / 4 := by field_simp
  set σ₁ := 1 - τ - 1 / (4 * h) with hσ₁def
  have hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hσ₁' : σ₁ ∈ Icc (0 : ℝ) (3 / 2) := ⟨hσ₁.1, by linarith [hσ₁.2]⟩
  have hσ₁s : σ₁ ∈ Icc (-(2 / 5) : ℝ) (7 / 5) := ⟨by linarith [hσ₁.1], by linarith [hσ₁.2]⟩
  obtain ⟨AG, TG, CG, hAG, hTG, hstG⟩ := hG.stirling
  obtain ⟨AΓ, TΓ, CΓ, hAΓ, hTΓ, hstΓ⟩ := (gammaShape_block hh le_rfl one_pos).stirling
  set a : ℝ := (h + κ - mainNu h τ) / 2 with ha
  set Ce : ℝ := 12 * |a| + 2 * h + 6 + |CG| with hCe
  set T₁ : ℝ := max (max TG TΓ) (max 16 (max Ce |CΓ|)) with hT₁
  set Lc : ℝ := (h - h * τ) * Real.log cG with hLc
  set K : ℝ := 2 * Real.exp Lc / (AG * h * AΓ) with hK
  refine ⟨K, by positivity, T₁, Real.exp Lc / AG * cG ^ (-(1 / 4) : ℝ) * (2 * Ce + 2 * |CΓ| + 3),
    le_max_of_le_right (le_max_left _ _), fun T hT => ?_⟩
  have hT16 : 16 ≤ T := le_trans (le_max_of_le_right (le_max_left _ _)) hT
  have hT0 : 0 < T := by linarith
  have hTG' : TG ≤ T := le_trans (le_max_of_le_left (le_max_left _ _)) hT
  have hTΓ' : TΓ ≤ T := le_trans (le_max_of_le_left (le_max_right _ _)) hT
  have hTCe : Ce ≤ T := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hT
  have hTCΓ : |CΓ| ≤ T :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hT
  obtain ⟨EG, hEG, hGeq⟩ := hstG σ₁ hσ₁' T hTG'
  obtain ⟨EΓ, hEΓ, hΓeq⟩ := hstΓ (1 / (4 * h)) ⟨h4'.le, by linarith⟩ T hTΓ'
  obtain ⟨δ₃, hδ₃, hB⟩ := signB_exp (σ := σ₁) hς hT16
  have hZ := zStar_log hσ₁ hT16
  have hC := cosBase_log hσ₁ hT16
  set s := line σ₁ T with hs
  have hsS : s ∈ mainStrip := line_mem_mainStrip hσ₁s T
  set δ₁ := Complex.log (zStar s) - ((2 * Real.log T : ℝ) : ℂ) with hδ₁
  set L₀ : ℂ := ((π * T / 2 : ℝ) : ℂ) - ((π * (σ₁ - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I with hL₀
  set δ₂ := Complex.log (cosBase s) - L₀ with hδ₂
  set SG := stirLog h κ cG σ₁ T with hSG
  set SΓ := stirLog h (0 - 1 / 2) (1 / h) (1 / (4 * h)) T with hSΓ
  set w : ℂ := (h : ℂ) * (line (τ + 1 / (4 * h)) (-T) - τ) with hw
  set β := mainBeta h κ ς with hβ
  set Pm : ℂ := conj SΓ - w * (Real.log (h * cG) : ℂ) + Complex.I * (π * w / 2 - β) with hPm
  set e₁ : ℂ := δ₁ * a - δ₂ * h + δ₃ - EG with he₁
  set e₂ : ℂ := conj EΓ with he₂
  set η : ℂ := Complex.exp (-2 * (Complex.I * (π * w / 2 - β))) with hη
  have hwe : w = ((1 / 4 : ℝ) : ℂ) + ((-(h * T) : ℝ) : ℂ) * Complex.I := by
    rw [hw]; apply Complex.ext <;> simp [line]; field_simp
  have hl1 : Real.log (h * cG) = Real.log h + Real.log cG := Real.log_mul hh.ne' hc.ne'
  have hl3 : Real.log (T / cG) = Real.log T - Real.log cG := Real.log_div hT0.ne' hc.ne'
  have hl4 : Real.log (T / (1 / h)) = Real.log T + Real.log h := by
    rw [Real.log_div hT0.ne' (by positivity), one_div, Real.log_inv]; ring
  have hl5 : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  have hKI : ((2 * Real.log T : ℝ) : ℂ) * a - L₀ * h + ((π * (1 - ς) / 4 : ℝ) : ℂ) * Complex.I - SG =
      Pm + Lc := by
    rw [hPm, hwe, hSG, hSΓ, hL₀, hβ, mainBeta, ha, mainNu, hLc, hσ₁def]
    apply Complex.ext
    · simp only [stirLog, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.div_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im]
      rw [hl1, hl5]
      norm_num
      field_simp
      ring
    · simp only [stirLog, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.div_im]
      rw [hl1, hl3, hl4]
      norm_num
      field_simp
      ring
  have hPre : Pm.re = -(1 / 4) * Real.log T - (1 / 4) * Real.log cG := by
    rw [hPm, hwe, hSΓ]
    simp only [stirLog, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.div_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im]
    rw [hl1, hl5]
    norm_num
    field_simp
    ring
  have hM : mainM G h κ τ (fun _ => 1) (signB ς) s =
      ((Real.exp Lc / AG : ℝ) : ℂ) * Complex.exp Pm * Complex.exp e₁ := by
    have hz0 := zStar_ne_zero hsS
    have hc0 := cosBase_ne_zero hsS
    have hA0 : ((AG : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hAG.ne'
    rw [mainM, mainH, hGeq, hB, Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hc0,
      exp_quot _ _ _ _ _ hA0]
    have hX : Complex.log (zStar s) * a - Complex.log (cosBase s) * h +
        (((π * (1 - ς) / 4 : ℝ) : ℂ) * Complex.I + δ₃) - (SG + EG) = Lc + Pm + e₁ := by
      rw [he₁, hδ₁, hδ₂]
      linear_combination hKI
    rw [hX, Complex.exp_add, Complex.exp_add]
    push_cast
    ring
  have hO : (K : ℂ) * oscMell h τ cG β (line (τ + 1 / (4 * h)) (-T)) =
      ((Real.exp Lc / AG : ℝ) : ℂ) * Complex.exp Pm * (Complex.exp e₂ * (1 + η)) := by
    have hΓ' : Complex.Gamma w = AΓ * Complex.exp (conj SΓ + e₂) := by
      have hw' : w = conj ((h : ℂ) * line (1 / (4 * h)) T + ((0 : ℝ) : ℂ)) := by
        rw [hw]; apply Complex.ext <;> simp [line]
      rw [hw', Complex.Gamma_conj]
      have := hΓeq
      simp only [gammaBlock, Complex.ofReal_one, Complex.one_cpow, one_mul] at this
      rw [this, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add]
    have hcos := cos_factor (π * w / 2 - β)
    have hexp : Complex.exp (conj SΓ + e₂) * Complex.exp (-w * (Real.log (h * cG) : ℂ)) *
        Complex.exp (Complex.I * (π * w / 2 - β)) = Complex.exp Pm * Complex.exp e₂ := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hPm]
      congr 1
      ring
    unfold oscMell
    rw [← hw, hΓ', hcos]
    have hA0 : (AG : ℂ) ≠ 0 := by exact_mod_cast hAG.ne'
    have hB0 : (AΓ : ℂ) ≠ 0 := by exact_mod_cast hAΓ.ne'
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    calc (K : ℂ) * (h * (AΓ * Complex.exp (conj SΓ + e₂)) *
          Complex.exp (-w * (Real.log (h * cG) : ℂ)) *
          (1 / 2 * Complex.exp (Complex.I * (π * w / 2 - β)) * (1 + η)))
        = ((Real.exp Lc / AG : ℝ) : ℂ) * (Complex.exp (conj SΓ + e₂) *
            Complex.exp (-w * (Real.log (h * cG) : ℂ)) *
            Complex.exp (Complex.I * (π * w / 2 - β))) * (1 + η) := by
          rw [hK]; push_cast; field_simp
      _ = _ := by rw [hexp]; ring
  have hηn : ‖η‖ ≤ 1 / T := by
    rw [hη, Complex.norm_exp]
    have : (-2 * (Complex.I * (π * w / 2 - β))).re = -(π * h * T) := by
      rw [hwe]; simp; ring
    rw [this]
    refine (exp_neg_le_inv (by positivity)).trans ?_
    have hπh : 1 ≤ π * h :=
      one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three]) hh1.le
    exact one_div_le_one_div_of_le hT0
      ((le_mul_of_one_le_left hT0.le hπh).trans (le_add_of_nonneg_right zero_le_one))
  have he₁n : ‖e₁‖ ≤ Ce / T := by
    have h1 : ‖δ₁‖ ≤ 12 / T := hZ
    have h2 : ‖δ₂‖ ≤ 2 / T := hC
    have hEG' : ‖EG‖ ≤ |CG| / T := hEG.trans (by gcongr; exact le_abs_self _)
    calc ‖e₁‖ ≤ ‖δ₁ * (a : ℂ)‖ + ‖δ₂ * (h : ℂ)‖ + ‖δ₃‖ + ‖EG‖ := by
          rw [he₁]
          have := norm_sub_le (δ₁ * (a : ℂ) - δ₂ * h + δ₃) EG
          have := norm_add_le (δ₁ * (a : ℂ) - δ₂ * h) δ₃
          have := norm_sub_le (δ₁ * (a : ℂ)) (δ₂ * h)
          linarith
      _ = ‖δ₁‖ * |a| + ‖δ₂‖ * h + ‖δ₃‖ + ‖EG‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hh]
      _ ≤ 12 / T * |a| + 2 / T * h + 6 / T + |CG| / T := by gcongr
      _ = Ce / T := by rw [hCe]; ring
  have he₂n : ‖e₂‖ ≤ |CΓ| / T := by
    rw [he₂, Complex.norm_conj]; exact hEΓ.trans (by gcongr; exact le_abs_self _)
  have hb1 : ‖e₁‖ ≤ 1 := he₁n.trans (by rw [div_le_one hT0]; exact hTCe)
  have hb2 : ‖e₂‖ ≤ 1 := he₂n.trans (by rw [div_le_one hT0]; exact hTCΓ)
  have hPn : ‖Complex.exp Pm‖ = T ^ (-(1 / 4) : ℝ) * cG ^ (-(1 / 4) : ℝ) := by
    rw [Complex.norm_exp, hPre, Real.rpow_def_of_pos hT0, Real.rpow_def_of_pos hc,
      ← Real.exp_add]
    ring_nf
  rw [hM, hO, ← mul_sub, norm_mul, norm_mul, hPn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hT54 : T ^ (-(5 / 4) : ℝ) = T ^ (-(1 / 4) : ℝ) * (1 / T) := by
    rw [show (-(5 / 4) : ℝ) = -(1 / 4) + -1 by norm_num, Real.rpow_add hT0, Real.rpow_neg_one]
    ring
  rw [hT54]
  calc Real.exp Lc / AG * (T ^ (-(1 / 4) : ℝ) * cG ^ (-(1 / 4) : ℝ)) *
        ‖Complex.exp e₁ - Complex.exp e₂ * (1 + η)‖
      ≤ Real.exp Lc / AG * (T ^ (-(1 / 4) : ℝ) * cG ^ (-(1 / 4) : ℝ)) *
        (2 * (Ce / T) + 2 * (|CΓ| / T) + 3 * (1 / T)) := by
        refine mul_le_mul_of_nonneg_left ((exp_sub_mul_bound hb1 hb2).trans ?_) (by positivity)
        linarith [he₁n, he₂n, hηn]
    _ = _ := by ring

theorem bound_of_large {f : ℝ → ℂ} (hf : Continuous f) {T₁ C : ℝ} (hT₁ : 1 ≤ T₁)
    (hlarge : ∀ t : ℝ, T₁ ≤ |t| → ‖f t‖ ≤ C * |t| ^ (-(5 / 4) : ℝ)) :
    ∃ C' : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C' * (1 + |t|) ^ (-(5 / 4) : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -T₁) (b := T₁)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨|C₀| * (1 + T₁) ^ (5 / 4 : ℝ) + |C| * 2 ^ (5 / 4 : ℝ), fun t => ?_⟩
  have hp : 0 < (1 + |t|) ^ (-(5 / 4) : ℝ) := by positivity
  rcases le_or_gt T₁ |t| with ht | ht
  · have ht0 : 0 < |t| := by linarith
    have h1 : |t| ^ (-(5 / 4) : ℝ) ≤ 2 ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ) := by
      have h2 : |t| ^ (-(5 / 4) : ℝ) ≤ ((1 + |t|) / 2) ^ (-(5 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul] at h2
      linarith
    calc ‖f t‖ ≤ C * |t| ^ (-(5 / 4) : ℝ) := hlarge t ht
      _ ≤ |C| * |t| ^ (-(5 / 4) : ℝ) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (2 ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ |C₀| * (1 + T₁) ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ) := by positivity
        nlinarith
  · have hmem : t ∈ Icc (-T₁) T₁ := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have h1 : 1 ≤ (1 + T₁) ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    calc ‖f t‖ ≤ C₀ := hC₀ t hmem
      _ ≤ |C₀| * ((1 + T₁) ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ)) := by
        nlinarith [le_abs_self C₀, abs_nonneg C₀]
      _ ≤ _ := by
        have : 0 ≤ |C| * 2 ^ (5 / 4 : ℝ) * (1 + |t|) ^ (-(5 / 4) : ℝ) := by positivity
        nlinarith

theorem oscMell_conj (h τ c β : ℝ) (z : ℂ) :
    oscMell h τ c β (conj z) = conj (oscMell h τ c β z) := by
  have e1 : (h : ℂ) * (conj z - τ) = conj ((h : ℂ) * (z - τ)) := by simp
  have e2 : -conj ((h : ℂ) * (z - τ)) * (Real.log (h * c) : ℂ) =
      conj (-((h : ℂ) * (z - τ)) * (Real.log (h * c) : ℂ)) := by simp
  have e3 : (π : ℂ) * conj ((h : ℂ) * (z - τ)) / 2 - β =
      conj ((π : ℂ) * ((h : ℂ) * (z - τ)) / 2 - β) := by
    simp only [map_sub, map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  unfold oscMell
  rw [e1, e2, e3, Complex.Gamma_conj, Complex.exp_conj, Complex.cos_conj]
  simp only [map_mul, Complex.conj_ofReal]

theorem oscMell_continuousAt {h τ c β : ℝ} (hh : 0 < h) {z : ℂ} (hz : τ < z.re) :
    ContinuousAt (oscMell h τ c β) z := by
  have hre : 0 < ((h : ℂ) * (z - τ)).re := by
    simp [Complex.mul_re]; nlinarith
  have hΓ : ContinuousAt (fun z : ℂ => Complex.Gamma ((h : ℂ) * (z - τ))) z := by
    refine ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt
    have := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  unfold oscMell
  exact ((continuousAt_const.mul hΓ).mul (by fun_prop)).mul (by fun_prop)

theorem stepC {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / (4 * h)) (hς : ς = 1 ∨ ς = -1) :
    ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, ∀ t : ℝ,
      ‖mainM G h κ τ (fun _ => 1) (signB ς) (line (1 - τ - 1 / (4 * h)) t) -
        K * oscMell h τ cG (mainBeta h κ ς) (1 - line (1 - τ - 1 / (4 * h)) t)‖ ≤
          C * (1 + |t|) ^ (-(5 / 4) : ℝ) := by
  obtain ⟨K, hK, T₁, C, hT₁, hlarge⟩ := stepC_large hG hτ hτ' hς
  have hh : 0 < h := hG.h_pos
  have h4 : 1 / (4 * h) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hG.h_gt]
  have h4' : 0 < 1 / (4 * h) := by positivity
  set σ₁ := 1 - τ - 1 / (4 * h) with hσ₁
  have hσpos : 0 < σ₁ := by linarith
  have hσle : σ₁ ≤ 7 / 5 := by linarith
  have hS : ∀ t : ℝ, line σ₁ t ∈ mainStrip := fun t => line_mem_mainStrip ⟨by linarith, hσle⟩ t
  have hre : ∀ t : ℝ, 0 < (line σ₁ t).re := fun t => by simpa using hσpos
  have hone : ∀ t : ℝ, 1 - line σ₁ t = line (τ + 1 / (4 * h)) (-t) := fun t => by
    apply Complex.ext <;> simp [line, hσ₁]; ring
  set f : ℝ → ℂ := fun t => mainM G h κ τ (fun _ => 1) (signB ς) (line σ₁ t) -
    K * oscMell h τ cG (mainBeta h κ ς) (1 - line σ₁ t) with hf
  have hfc : Continuous f := by
    refine (mainM_line_continuous hG τ ς hσpos hσle).sub (continuous_const.mul ?_)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine ContinuousAt.comp (g := oscMell h τ cG (mainBeta h κ ς)) (oscMell_continuousAt hh ?_)
      (by unfold line; fun_prop)
    rw [hone]; simp; linarith
  have hconj : ∀ t : ℝ, f (-t) = conj (f t) := by
    intro t
    have hl : line σ₁ (-t) = conj (line σ₁ t) := (conj_line σ₁ t).symm
    simp only [hf]
    rw [hl, mainM_conj hG τ ς (hre t) (hS t), show (1 : ℂ) - conj (line σ₁ t) =
      conj (1 - line σ₁ t) by simp, oscMell_conj, map_sub, map_mul, Complex.conj_ofReal]
  obtain ⟨C', hC'⟩ := bound_of_large hfc (by linarith : (1 : ℝ) ≤ T₁) (C := C) (fun t ht => by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht ⊢
      have := hlarge t ht
      simp only [hf, hone]
      exact this
    · rw [abs_of_nonpos h0] at ht ⊢
      have := hlarge (-t) ht
      rw [show f t = f (-(-t)) by rw [neg_neg], hconj, Complex.norm_conj]
      simp only [hf, hone]
      exact this)
  exact ⟨K, hK, C', hC'⟩

end Selberg
