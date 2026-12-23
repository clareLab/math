module

public import SelbergOrthogonality.GapTwo.StdMellin
public import SelbergOrthogonality.GapTwo.StdFE

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def cS (C₀ : ℝ) (A : Archimedean) (s : ℂ) : ℂ := C₀ * Complex.exp (cstU A s)

theorem re_shift_lt_one (A : Archimedean) (hd : 0 < A.degree) (hd2 : A.degree < 2) {s : ℂ}
    (hs : s.re ≤ 3 / 2) (t : ℝ) : (s + wline t / A.degree).re < 1 := by
  have e : (s + wline t / A.degree).re = s.re + cLine / A.degree := by
    simp [wline, Complex.div_re, Complex.normSq_ofReal]
    field_simp
  rw [e, cLine]
  have : -9 / 2 / A.degree < -9 / 4 := by
    rw [div_lt_iff₀ hd]; nlinarith
  linarith

theorem continuousOn_phi (A : Archimedean) (hd : 0 < A.degree) (hd2 : A.degree < 2) (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => PhiK A α p.1 (wline p.2)) {p | p.1.re ≤ 3 / 2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  unfold PhiK
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) ?_
  · exact continuous_gamma_wline.continuousAt.comp continuous_snd.continuousAt
  · exact (Continuous.continuousAt (by unfold wline; fun_prop))
  · exact (Continuous.continuousAt (by unfold wline; fun_prop))
  · have hRt := (differentiableAt_Rt A (re_shift_lt_one A hd hd2 hp p.2)).continuousAt
    exact ContinuousAt.comp (g := Rt A) (f := fun q : ℂ × ℝ => q.1 + wline q.2 / A.degree) hRt
      (show Continuous (fun q : ℂ × ℝ => q.1 + wline q.2 / A.degree) by unfold wline; fun_prop).continuousAt

theorem phi_bounds (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S : ℝ, ∃ V M B : ℝ, 1 ≤ V ∧ 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, ‖s‖ ≤ S → s.re ≤ 3 / 2 →
        (∀ t : ℝ, |t| ≤ V → ‖PhiK A α s (wline t)‖ ≤ M) ∧
        (∀ t : ℝ, t ≤ -V → ‖PhiK A α s (wline t)‖ ≤ M * Real.exp (-(π * |t|)) * (1 + |t|) ^ B) ∧
        (∀ t : ℝ, V ≤ t → ‖PhiK A α s (wline t) - cS C₀ A s * wline t ^ (-betaS A s)‖ ≤
          M * ‖wline t‖ ^ (-(betaS A s).re - 1)) ∧
        (∀ t : ℝ, ‖cS C₀ A s * wline t ^ (-betaS A s)‖ ≤ M * ‖wline t‖ ^ (-(betaS A s).re)) := by
  obtain ⟨C₀, hC₀, hup⟩ := phi_line_upper A hθ hd hα
  refine ⟨C₀, hC₀, fun S => ?_⟩
  obtain ⟨V₂, K₂, hV₂, hK₂, hU⟩ := hup S
  obtain ⟨V₁, K₁, hV₁, hK₁, hL⟩ := phi_line_lower A hθ hd hα S
  obtain ⟨M₁, hM₁⟩ := exists_re_bound (continuous_cstU A) S
  set V := max (max V₁ V₂) 1 with hV
  have hcomp : IsCompact ({p : ℂ × ℝ | ‖p.1‖ ≤ S ∧ p.1.re ≤ 3 / 2 ∧ |p.2| ≤ V}) := by
    have h1 : IsCompact ((Metric.closedBall (0 : ℂ) S ∩ {s : ℂ | s.re ≤ 3 / 2}) ×ˢ Icc (-V) V) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_re continuous_const)).prod
        isCompact_Icc
    convert h1 using 1
    ext p
    simp [abs_le, Metric.mem_closedBall, dist_zero_right, and_assoc]
  obtain ⟨Mm, hMm⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_phi A hd hd2 α).mono fun p hp => hp.2.1)
  set B := A.degree * (S + 1) with hB
  have hS0 : ∀ s : ℂ, ‖s‖ ≤ S → 0 ≤ S := fun s hs => (norm_nonneg s).trans hs
  refine ⟨V, max (max Mm 0) (max (K₁ * 5 ^ B) (max K₂ (C₀ * Real.exp M₁ * Real.exp (π * (A.degree * S))))),
    max |B| 0, le_max_right _ _, by positivity, le_max_right _ _, fun s hs hsre => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    exact (hMm (s, t) ⟨hs, hsre, ht⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro t ht
    have hB0 : 0 ≤ B := by rw [hB]; nlinarith [hS0 s hs]
    have h1 := hL s hs t (ht.trans (neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))))
    have hw5 : ‖wline t‖ ≤ 5 * (1 + |t|) := by
      have := Complex.norm_le_abs_re_add_abs_im (wline t)
      rw [wline_re, wline_im, cLine] at this
      norm_num at this
      linarith [abs_nonneg t]
    have h2 : ‖wline t‖ ^ B ≤ 5 ^ B * (1 + |t|) ^ (max |B| 0) := by
      rw [show max |B| 0 = B by rw [abs_of_nonneg hB0, max_eq_left hB0]]
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) hw5 hB0
    calc ‖PhiK A α s (wline t)‖ ≤ K₁ * Real.exp (-(π * |t|)) * ‖wline t‖ ^ B := h1
      _ ≤ K₁ * Real.exp (-(π * |t|)) * (5 ^ B * (1 + |t|) ^ (max |B| 0)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (K₁ * 5 ^ B) * Real.exp (-(π * |t|)) * (1 + |t|) ^ (max |B| 0) := by ring
      _ ≤ _ := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
  · intro t ht
    have h1 := hU s hs t (le_trans ((le_max_right _ _).trans (le_max_left _ _)) ht)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro t
    have hw0 := wline_ne_zero t
    unfold cS
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₀, Complex.norm_exp]
    have h1 : Real.exp (cstU A s).re ≤ Real.exp M₁ := Real.exp_le_exp.mpr (hM₁ s hs)
    have h2 := norm_cpow_neg_le (β := betaS A s) hw0
    have h3 : Real.exp (π * |(betaS A s).im|) ≤ Real.exp (π * (A.degree * S)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_im_betaS_le A hd hs) pi_pos.le)
    calc C₀ * Real.exp (cstU A s).re * ‖wline t ^ (-betaS A s)‖
        ≤ C₀ * Real.exp M₁ * (‖wline t‖ ^ (-(betaS A s).re) * Real.exp (π * (A.degree * S))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (C₀ * Real.exp M₁ * Real.exp (π * (A.degree * S))) * ‖wline t‖ ^ (-(betaS A s).re) := by
          ring
      _ ≤ _ := by
          gcongr
          exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end Selberg.GapTwo.Std
