module

public import PrimeNumberTheoremAnd.StrongPNT
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section

noncomputable section
open Complex Set Metric MeasureTheory Filter
open scoped Classical

namespace Selberg.ShortPrimes

theorem contour_factor_norm : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
  exact (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])

private theorem compact_mellin_bound {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F)
    (hFsupp : F.support ⊆ Icc (1 / 2) 2) (Fnonneg : ∀ x > 0, 0 ≤ F x)
    (mass_one : ∫ x in Ioi 0, F x / x = 1) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖mellin (fun t => (F t : ℂ)) z‖ ≤ 2 := by
  let J : Set ℝ := Icc (1 / 2) 2
  have hJ : J ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  have hzero (t : ℝ) (ht : t ∉ J) : F t = 0 := by
    by_contra hn
    exact ht (hFsupp hn)
  have hmass : ∫ t in J, F t / t = 1 := by
    rw [← SetIntegral.integral_eq_integral_inter_of_support_subset_Icc (f := fun t => F t / t) (a := 1 / 2) (b := 2) (s := Ioi 0) ?_ hJ, mass_one]
    intro t ht
    by_contra hnot
    exact ht (by simp [hzero t hnot])
  have hI : IntegrableOn (fun t => F t / t) J := by
    apply (diffF.continuous.continuousOn.div continuous_id.continuousOn
      (fun t ht => (hJ ht).ne')).integrableOn_compact isCompact_Icc
  unfold mellin
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset_Icc (s := Ioi 0) (a := 1 / 2) (b := 2) ?_ hJ]
  · calc
      _ ≤ ∫ t in J, ‖(t : ℂ) ^ (z - 1) • (F t : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in J, 2 * (F t / t) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (hI.const_mul 2)
        filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J from measurableSet_Icc)] with t ht
        have ht0 : 0 < t := hJ ht
        have hp : t ^ z.re ≤ 2 := calc
          _ ≤ (2 : ℝ) ^ z.re := Real.rpow_le_rpow ht0.le ht.2 hz0
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hz1
          _ = 2 := Real.rpow_one _
        rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Fnonneg t ht0), Real.rpow_sub ht0,
          Real.rpow_one]
        calc t ^ z.re / t * F t ≤ 2 / t * F t :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp ht0.le) (Fnonneg t ht0)
          _ = 2 * (F t / t) := by ring
      _ = 2 := by rw [integral_const_mul, hmass, mul_one]
  · intro t ht
    by_contra hnot
    exact ht (by simp [hzero t hnot])

theorem smoothed_mellin_bound {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F)
    (hFsupp : F.support ⊆ Icc (1 / 2) 2) (Fnonneg : ∀ x > 0, 0 ≤ F x)
    (mass_one : ∫ x in Ioi 0, F x / x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ s : ℂ, 0 < s.re → s.re ≤ 1 →
      ‖mellin (fun t => (Smooth1 F ε t : ℂ)) s‖ ≤ C / ‖s‖ := by
  refine ⟨2, by norm_num, fun ε hε hε1 s hs0 hs1 => ?_⟩
  have hre : ((ε : ℂ) * s).re = ε * s.re := by simp [Complex.mul_re]
  have hm := compact_mellin_bound diffF hFsupp Fnonneg mass_one
    (z := (ε : ℂ) * s) (by rw [hre]; positivity)
    (by rw [hre]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hs1)])
  rw [MellinOfSmooth1a diffF hFsupp hε hs0, norm_mul, norm_inv]
  exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (norm_nonneg s))).trans_eq
    (by ring)

theorem smoothed_outer_edges {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F)
    (hFsupp : F.support ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 < x → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ T : ℝ, 3 ≤ T →
    ∀ D : ℝ, 0 ≤ D →
    (∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → |s.im| = T →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ D * T) →
    ‖I₂ F ε T x (3 / 4)‖ ≤ C * D * x / (ε * T) ∧
    ‖I₈ F ε T x (3 / 4)‖ ≤ C * D * x / (ε * T) := by
  obtain ⟨K, hK, hM⟩ := MellinOfSmooth1b diffF hFsupp
  refine ⟨2 * K * Real.exp 1, by positivity, ?_⟩
  intro x hx ε hε hε1 T hT D hD hzeta
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).2 (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  let b := 1 + (Real.log x)⁻¹
  have hb₁ : (3 / 4 : ℝ) ≤ b := by
    dsimp [b]
    have := inv_nonneg.mpr hlog0.le
    linarith
  have hb₂ : b ≤ 2 := by
    dsimp [b]
    have : (Real.log x)⁻¹ ≤ 1 := (inv_le_one₀ hlog0).2 hlog.le
    linarith
  have hxpow : x ^ b = Real.exp 1 * x := by
    dsimp [b]
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0,
      mul_inv_cancel₀ hlog0.ne', mul_comm]
  have hbound (y : ℝ) (hy : |y| = T) (σ : ℝ) (hσ : σ ∈ Icc (3 / 4) b) :
      ‖SmoothedChebyshevIntegrand F ε x ((σ : ℂ) + y * I)‖ ≤ K * Real.exp 1 * D * x / (ε * T) := by
    let s : ℂ := (σ : ℂ) + y * I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = y := by simp [s]
    have hs : T ≤ ‖s‖ := by rw [← hy, ← hsim]; exact Complex.abs_im_le_norm _
    have hm := hM (3 / 4) (by norm_num) s (by rw [hsre]; exact hσ.1)
      (by rw [hsre]; exact hσ.2.trans hb₂) ε hε hε1
    have hM' : ‖mellin (fun t => (Smooth1 F ε t : ℂ)) s‖ ≤ K * (ε * T ^ 2)⁻¹ :=
      hm.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by gcongr)) hK.le)
    have hz := hzeta s (by rw [hsre]; exact hσ.1) (by rw [hsre]; exact hσ.2.trans hb₂) (by rw [hsim, hy])
    have hpow : ‖(x : ℂ) ^ s‖ ≤ Real.exp 1 * x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hsre, ← hxpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hσ.2
    change ‖SmoothedChebyshevIntegrand F ε x s‖ ≤ _
    simp only [SmoothedChebyshevIntegrand, norm_mul, neg_div, norm_neg]
    calc _ ≤ D * T * (K * (ε * T ^ 2)⁻¹) * (Real.exp 1 * x) := by gcongr
      _ = _ := by field_simp
  have hInt (y : ℝ) (hy : |y| = T) :
      ‖(1 / (2 * (Real.pi : ℂ) * I)) * ∫ σ in (3 / 4 : ℝ)..b,
        SmoothedChebyshevIntegrand F ε x ((σ : ℂ) + y * I)‖ ≤
          2 * K * Real.exp 1 * D * x / (ε * T) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) contour_factor_norm).trans ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const' hb₁ (fun σ hσ => hbound y hy σ hσ)
    refine h.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hb₁)]
    calc _ ≤ (K * Real.exp 1 * D * x / (ε * T)) * 2 := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  constructor
  · simpa [I₂, b, sub_eq_add_neg, neg_mul] using hInt (-T) (by simp [abs_of_pos hT0])
  · simpa [I₈, b] using hInt T (abs_of_pos hT0)

theorem smoothed_inner_edges {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F)
    (hFsupp : F.support ⊆ Icc (1 / 2) 2)
    (Fnonneg : ∀ x > 0, 0 ≤ F x) (mass_one : ∫ x in Ioi 0, F x / x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∀ T : ℝ, 0 < T → ∀ y D : ℝ, |y| = T → 0 ≤ D →
    (∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 → |s.im| = |y| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ D) →
    ‖HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) y‖ ≤
      C * D * x ^ (3 / 4 : ℝ) / T := by
  refine ⟨2, by norm_num, ?_⟩
  intro x hx ε hε hε1 T hT y D hy hD hzeta
  have hx0 : 0 < x := by linarith
  have hbound (σ : ℝ) (hσ : σ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
      ‖SmoothedChebyshevIntegrand F ε x ((σ : ℂ) + y * I)‖ ≤ D * (2 / T) * x ^ (3 / 4 : ℝ) := by
    let s : ℂ := (σ : ℂ) + y * I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = y := by simp [s]
    have hs0 : 0 < s.re := by rw [hsre]; linarith [hσ.1]
    have hs : T ≤ ‖s‖ := by rw [← hy, ← hsim]; exact Complex.abs_im_le_norm _
    have hεre : ((ε : ℂ) * s).re = ε * σ := by simp [hsre, Complex.mul_re]
    have hM := compact_mellin_bound diffF hFsupp Fnonneg mass_one
      (z := (ε : ℂ) * s) (by rw [hεre]; positivity [hσ.1]) (by rw [hεre]; nlinarith [hσ.1, hσ.2])
    have hm : ‖mellin (fun t => (Smooth1 F ε t : ℂ)) s‖ ≤ 2 / T := by
      rw [MellinOfSmooth1a diffF hFsupp hε hs0, norm_mul, norm_inv]
      calc _ ≤ T⁻¹ * 2 := mul_le_mul (inv_anti₀ hT hs) hM (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hz := hzeta s (by rw [hsre]; exact hσ.1) (by rw [hsre]; exact hσ.2) (by rw [hsim])
    have hpow : ‖(x : ℂ) ^ s‖ ≤ x ^ (3 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hsre]
      exact Real.rpow_le_rpow_of_exponent_le hx hσ.2
    change ‖SmoothedChebyshevIntegrand F ε x s‖ ≤ _
    simp only [SmoothedChebyshevIntegrand, norm_mul, neg_div, norm_neg]
    gcongr
  unfold HIntegral
  refine (intervalIntegral.norm_integral_le_of_norm_le_const' (by norm_num) hbound).trans ?_
  rw [show |(3 / 4 : ℝ) - 1 / 4| = 1 / 2 by norm_num]
  have hnonneg : 0 ≤ D * (2 / T) * x ^ (3 / 4 : ℝ) := by positivity
  calc _ ≤ (D * (2 / T) * x ^ (3 / 4 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) hnonneg
    _ = _ := by ring

end Selberg.ShortPrimes
