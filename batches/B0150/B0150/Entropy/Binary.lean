module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0150

open Real Set

theorem log_sub_log_div_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (log (1 + s) - log (1 - s)) / s ≤ (log (1 + t) - log (1 - t)) / t := by
  have ht0 : 0 < t := hs.trans_le hst
  have h1 := (hasSum_log_sub_log_of_abs_lt_one (x := s)
    (by rw [abs_of_pos hs]; linarith)).div_const s
  have h2 := (hasSum_log_sub_log_of_abs_lt_one (x := t)
    (by rw [abs_of_pos ht0]; linarith)).div_const t
  have e : ∀ (k : ℕ) (x : ℝ), x ≠ 0 →
      2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) / x = 2 * (1 / (2 * k + 1)) * x ^ (2 * k) :=
    fun k x hx => by rw [pow_succ, ← mul_assoc, mul_div_assoc, div_self hx, mul_one]
  refine hasSum_le (fun k => ?_) h1 h2
  rw [e k s hs.ne', e k t ht0.ne']
  gcongr

theorem negMulLog_one_add_add_negMulLog_one_sub_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ negMulLog (1 + s) + negMulLog (1 - s) + 2 * log 2 * s ^ 2 := by
  set F : ℝ → ℝ := fun x => negMulLog (1 + x) + negMulLog (1 - x) + 2 * log 2 * x ^ 2
    with hFdef
  show 0 ≤ F s
  have hd : ∀ x, -1 < x → x < 1 →
      HasDerivAt F (4 * log 2 * x - (log (1 + x) - log (1 - x))) x := by
    intro x h1 h2
    have e1 := (hasDerivAt_negMulLog (by linarith : (0 : ℝ) < 1 + x).ne').comp x
      ((hasDerivAt_id x).const_add 1)
    have e2 := (hasDerivAt_negMulLog (by linarith : (0 : ℝ) < 1 - x).ne').comp x
      ((hasDerivAt_id x).const_sub 1)
    have e3 := (hasDerivAt_pow 2 x).const_mul (2 * log 2)
    exact ((e1.add e2).add e3).congr_deriv (by
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring)
  have hcont : Continuous F := by
    rw [hFdef]
    fun_prop
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hF1 : F 1 = 0 := by
    simp only [hFdef]
    norm_num [negMulLog]
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, hF0]
  rcases hs1.eq_or_lt with h1 | h1
  · rw [h1, hF1]
  by_cases hR : (log (1 + s) - log (1 - s)) / s ≤ 4 * log 2
  · have hmono : MonotoneOn F (Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont.continuousOn
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
        have h := (log_sub_log_div_le hx.1 hx.2.le h1).trans hR
        rw [div_le_iff₀ hx.1] at h
        linarith
    have := hmono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    linarith
  · have hanti : AntitoneOn F (Icc s 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s 1) hcont.continuousOn
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x (by linarith [hx.1]) hx.2).deriv]
        have h := (lt_of_not_ge hR).trans_le (log_sub_log_div_le h0 hx.1.le hx.2)
        rw [lt_div_iff₀ (h0.trans hx.1)] at h
        linarith
    have := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
    linarith

theorem four_mul_log_two_mul_le_binEntropy {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    4 * log 2 * (t * (1 - t)) ≤ binEntropy t := by
  have hh : negMulLog 2⁻¹ = 2⁻¹ * log 2 := by
    simp only [negMulLog, log_inv]
    ring
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 4 * log 2 * (t * (1 - t)) ≤ binEntropy t := by
    intro t h0 h1
    have hs := negMulLog_one_add_add_negMulLog_one_sub_nonneg (s := 1 - 2 * t)
      (by linarith) (by linarith)
    have h3 : negMulLog t = 2⁻¹ * negMulLog (1 - (1 - 2 * t)) +
        (1 - (1 - 2 * t)) * (2⁻¹ * log 2) := by
      have e := negMulLog_mul (1 - (1 - 2 * t)) 2⁻¹
      rw [hh, show (1 - (1 - 2 * t)) * 2⁻¹ = t by ring] at e
      exact e
    have h4 : negMulLog (1 - t) = 2⁻¹ * negMulLog (1 + (1 - 2 * t)) +
        (1 + (1 - 2 * t)) * (2⁻¹ * log 2) := by
      have e := negMulLog_mul (1 + (1 - 2 * t)) 2⁻¹
      rw [hh, show (1 + (1 - 2 * t)) * 2⁻¹ = 1 - t by ring] at e
      exact e
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h3, h4]
    linarith
  rcases le_total t (1 / 2) with ht | ht
  · exact key t h0 ht
  · have := key (1 - t) (by linarith) (by linarith)
    rw [binEntropy_one_sub] at this
    linarith

theorem log_two_le_binEntropy_add_binEntropy {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    log 2 ≤ binEntropy (‖a‖ ^ 2) + binEntropy (‖a + b‖ ^ 2 / 2) := by
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hprod : ‖a + b‖ * ‖a - b‖ = ‖a ^ 2 - b ^ 2‖ := by
    rw [← norm_mul]
    ring_nf
  have hrev : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a ^ 2 - b ^ 2‖ := by
    have := abs_norm_sub_norm_le (a ^ 2) (b ^ 2)
    simpa [norm_pow] using this
  have hsq : (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 ≤ (‖a + b‖ * ‖a - b‖) ^ 2 := by
    rw [hprod, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hrev 2
  have hp0 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hq0 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
  have hr0 : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _
  have hs0 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have e1 := four_mul_log_two_mul_le_binEntropy hp0 (by linarith)
  have e2 := four_mul_log_two_mul_le_binEntropy (t := ‖a + b‖ ^ 2 / 2) (by positivity)
    (by linarith)
  have hl : 0 < log 2 := log_pos one_lt_two
  have hk : 1 ≤ 4 * (‖a‖ ^ 2 * (1 - ‖a‖ ^ 2)) +
      4 * (‖a + b‖ ^ 2 / 2 * (1 - ‖a + b‖ ^ 2 / 2)) := by
    have e3 : 1 - ‖a + b‖ ^ 2 / 2 = ‖a - b‖ ^ 2 / 2 := by linarith
    have e4 : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [e3, e4]
    have e5 : (‖a + b‖ * ‖a - b‖) ^ 2 = ‖a + b‖ ^ 2 * ‖a - b‖ ^ 2 := by ring
    nlinarith
  nlinarith

end B0150
