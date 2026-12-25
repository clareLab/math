module

public import SelbergOrthogonality.Recovery.MainTermBounds

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

theorem stirLog_re (h κ c σ t : ℝ) :
    (stirLog h κ c σ t).re = (h * σ + κ) * Real.log t - h * σ * Real.log c - π * h * t / 2 := by
  simp [stirLog]


theorem continuous_line₂ : Continuous (fun p : ℝ × ℝ => line p.1 p.2) := by unfold line; fun_prop

theorem gamma_profile_pos (h κ σ t : ℝ) :
    0 < (1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2)) := by positivity

theorem MainTermGamma.norm_large {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) :
    ∃ A T D : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ σ ∈ Icc (0 : ℝ) (3 / 2), ∀ t : ℝ, T ≤ t →
      ∃ δ : ℝ, |δ| ≤ D ∧ ‖G (line σ t)‖ =
        A * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2))) * Real.exp δ := by
  obtain ⟨A, T, C, hA, hT, hst⟩ := hG.stirling
  have hh : 0 < h := by linarith [hG.h_gt]
  refine ⟨A, T, ((3 / 2) * h + |κ|) * Real.log 2 + (3 / 2) * h * |Real.log cG| + |C|, hA, hT,
    fun σ hσ t ht => ?_⟩
  obtain ⟨E, hE, hGE⟩ := hst σ hσ t ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have habs : |t| = t := abs_of_pos ht0
  set e := h * σ + κ with he
  refine ⟨e * (Real.log t - Real.log (1 + t)) - h * σ * Real.log cG + E.re, ?_, ?_⟩
  · have hl1 : 0 ≤ Real.log (1 + t) - Real.log t := by
      have := Real.log_le_log ht0 (show t ≤ 1 + t by linarith); linarith
    have hl2 : Real.log (1 + t) - Real.log t ≤ Real.log 2 := by
      rw [← Real.log_div (by linarith) ht0.ne']
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ ht0]; linarith)
    have he' : |e| ≤ (3 / 2) * h + |κ| := by
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hh, abs_of_nonneg hσ.1]
      have := hσ.2
      nlinarith
    have h1 : |e * (Real.log t - Real.log (1 + t))| ≤ ((3 / 2) * h + |κ|) * Real.log 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hl1]
      exact mul_le_mul he' hl2 hl1 (by positivity)
    have h2 : |h * σ * Real.log cG| ≤ (3 / 2) * h * |Real.log cG| := by
      rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg hσ.1]
      nlinarith [mul_nonneg (mul_nonneg hh.le (abs_nonneg (Real.log cG))) (sub_nonneg.mpr hσ.2)]
    have h3 : |E.re| ≤ |C| := by
      refine (Complex.abs_re_le_norm E).trans (hE.trans ?_)
      have hC : 0 ≤ C := by
        have := (norm_nonneg E).trans hE
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (by linarith))
      rw [abs_of_nonneg hC, div_le_iff₀ ht0]
      nlinarith [mul_nonneg hC (sub_nonneg.mpr ht1)]
    calc |e * (Real.log t - Real.log (1 + t)) - h * σ * Real.log cG + E.re|
        ≤ |e * (Real.log t - Real.log (1 + t))| + |h * σ * Real.log cG| + |E.re| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by linarith
  · rw [hGE, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, Complex.norm_exp,
      Complex.add_re, stirLog_re, habs, Real.rpow_def_of_pos (by linarith)]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    rw [he]
    ring

theorem MainTermGamma.norm_neg {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) : ‖G (line σ (-t))‖ = ‖G (line σ t)‖ := by
  rw [← conj_line, hG.conj_symm _ (by simpa using hσ), Complex.norm_conj]

theorem MainTermGamma.bounds {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 3 / 2) :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ 0 < C0 ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      c0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2))) ≤ ‖G (line σ t)‖ ∧
        ‖G (line σ t)‖ ≤ C0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2))) := by
  obtain ⟨A, T, D, hA, hT, hlarge⟩ := hG.norm_large
  have hh : 0 < h := by linarith [hG.h_gt]
  set K := Icc a b ×ˢ Icc (-T) T with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(a, 0), ⟨left_mem_Icc.mpr hab, ⟨by linarith, by linarith⟩⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖G (line p.1 p.2)‖) K := by
    refine continuous_norm.comp_continuousOn ?_
    refine hG.diff.continuousOn.comp continuous_line₂.continuousOn ?_
    intro p hp
    simp only [mem_ofPred_eq, line_re]
    linarith [hp.1.1]
  obtain ⟨pm, hpm, hmin⟩ := hKc.exists_isMinOn hKne hcont
  obtain ⟨pM, hpM, hmax⟩ := hKc.exists_isMaxOn hKne hcont
  set m := ‖G (line pm.1 pm.2)‖ with hm
  set Mx := ‖G (line pM.1 pM.2)‖ with hMx
  have hm0 : 0 < m := by
    rw [hm, norm_pos_iff]
    exact hG.ne_zero _ (by simp only [line_re]; linarith [hpm.1.1])
  set E0 := (3 / 2) * h + |κ| with hE0
  have hE0' : ∀ σ ∈ Icc a b, |h * σ + κ| ≤ E0 := by
    intro σ hσ
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith [hσ.1])]
    have := hσ.2
    nlinarith
  refine ⟨min (A * Real.exp (-D)) (m / (1 + T) ^ E0),
    max (A * Real.exp D) (Mx * ((1 + T) ^ E0 * Real.exp (π * h * T / 2))),
    lt_min (by positivity) (by positivity),
    lt_max_of_lt_left (by positivity), fun σ hσ t => ?_⟩
  have hσ' : σ ∈ Icc (0 : ℝ) (3 / 2) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set P := (1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2)) with hP
  have hP0 : 0 < P := gamma_profile_pos h κ σ t
  rcases le_or_gt T |t| with htT | htT
  · have hrep : ∃ δ : ℝ, |δ| ≤ D ∧ ‖G (line σ t)‖ = A * P * Real.exp δ := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at htT
        exact hlarge σ hσ' t htT
      · rw [abs_of_neg ht0] at htT
        obtain ⟨δ, hδ, hEq⟩ := hlarge σ hσ' (-t) htT
        refine ⟨δ, hδ, ?_⟩
        rw [← hG.norm_neg hσ0 t, hEq, abs_neg]
    obtain ⟨δ, hδ, hEq⟩ := hrep
    rw [hEq]
    have h1 : Real.exp (-D) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith [neg_abs_le δ])
    have h2 : Real.exp δ ≤ Real.exp D := Real.exp_le_exp.mpr (by linarith [le_abs_self δ])
    constructor
    · calc min (A * Real.exp (-D)) (m / (1 + T) ^ E0) * P ≤ A * Real.exp (-D) * P := by
            gcongr; exact min_le_left _ _
        _ ≤ A * P * Real.exp δ := by
            rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · calc A * P * Real.exp δ ≤ A * Real.exp D * P := by
            rw [mul_right_comm A (Real.exp D)]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hmem : (σ, t) ∈ K := ⟨hσ, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩
    have hlo : m ≤ ‖G (line σ t)‖ := hmin hmem
    have hhi : ‖G (line σ t)‖ ≤ Mx := hmax hmem
    have hX1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hXT : 1 + |t| ≤ 1 + T := by linarith
    have hPu : P ≤ (1 + T) ^ E0 := by
      have h1 := rpow_le_of_one_le hX1 hXT (hE0' σ hσ)
      have h2 : Real.exp (-(π * h * |t| / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by have := mul_nonneg (mul_nonneg pi_pos.le hh.le) (abs_nonneg t); linarith)
      have : P ≤ (1 + |t|) ^ (h * σ + κ) := by
        rw [hP]; exact mul_le_of_le_one_right (by positivity) h2
      linarith
    have hPl : (1 + T) ^ (-E0) * Real.exp (-(π * h * T / 2)) ≤ P := by
      have h1 := rpow_ge_of_one_le hX1 hXT (hE0' σ hσ)
      have h2 : Real.exp (-(π * h * T / 2)) ≤ Real.exp (-(π * h * |t| / 2)) :=
        Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_left htT.le (mul_nonneg pi_pos.le hh.le); linarith)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hT1 : 0 < 1 + T := by linarith
    constructor
    · calc min (A * Real.exp (-D)) (m / (1 + T) ^ E0) * P ≤ m / (1 + T) ^ E0 * P := by
            gcongr; exact min_le_right _ _
        _ ≤ m / (1 + T) ^ E0 * (1 + T) ^ E0 := by gcongr
        _ = m := by field_simp
        _ ≤ _ := hlo
    · calc ‖G (line σ t)‖ ≤ Mx := hhi
        _ = Mx * ((1 + T) ^ E0 * Real.exp (π * h * T / 2)) *
              ((1 + T) ^ (-E0) * Real.exp (-(π * h * T / 2))) := by
            rw [Real.rpow_neg hT1.le, Real.exp_neg]
            field_simp
        _ ≤ Mx * ((1 + T) ^ E0 * Real.exp (π * h * T / 2)) * P := by
            have : 0 ≤ Mx := norm_nonneg _
            gcongr
        _ ≤ _ := by gcongr; exact le_max_right _ _

end Selberg
