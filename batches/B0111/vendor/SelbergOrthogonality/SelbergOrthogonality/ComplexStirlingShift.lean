module

public import SelbergOrthogonality.ComplexStirling

@[expose] public section

noncomputable section
open Filter Real Set
open scoped Topology

namespace Selberg

theorem log_add_real_div {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hRe : 0 ≤ z.re)
    (hpos : 0 < (1+(b:ℂ)/z).re) :
    Complex.log (z+b) = Complex.log z + Complex.log (1+(b:ℂ)/z) := by
  have h₁ : 1+(b:ℂ)/z ≠ 0 := fun e => by simp [e] at hpos
  have h₂ := Complex.abs_arg_le_pi_div_two_iff.mpr hRe
  have h₃ := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  have he : z*(1+(b:ℂ)/z) = z+b := by field_simp
  rw [← he, Complex.log_mul hz h₁]
  rw [abs_le] at h₂
  rw [abs_lt] at h₃
  exact ⟨by linarith [h₂.1,h₃.1], by linarith [h₂.2,h₃.2]⟩

theorem norm_stirlingLog_shift_error {z : ℂ} {b B : ℝ} (hRe : 0 ≤ z.re)
    (hb : |b| ≤ B) (hB : 1 ≤ B) (hz : 2*B ≤ ‖z‖) :
    ‖stirlingLog (z+b)-stirlingLog z-(b:ℂ)*Complex.log z‖ ≤ 4*B^2/‖z‖ := by
  have hp : 0 < ‖z‖ := by linarith
  have hzero := norm_ne_zero_iff.mp hp.ne'
  let w := (b:ℂ)/z
  have hw₀ : ‖w‖ ≤ B/‖z‖ := by
    rw [show ‖w‖ = |b|/‖z‖ by simp [w]]
    gcongr
  have hw : ‖w‖ ≤ 1/2 := hw₀.trans ((div_le_iff₀ hp).2 (by linarith))
  have h₁ : 0 < (1+w).re := by
    rw [Complex.add_re, Complex.one_re]
    have hh := (Complex.abs_re_le_norm w).trans hw
    rw [abs_le] at hh
    linarith [hh.1]
  have hlog := log_add_real_div hzero hRe h₁
  have hmodel : stirlingLog (z+b)-stirlingLog z-(b:ℂ)*Complex.log z =
      (z+b-1/2)*(Complex.log (1+w)-w)+((b:ℂ)-1/2)*w := by
    unfold stirlingLog
    rw [hlog]
    dsimp [w]
    field_simp
    ring
  have hnorm : ‖Complex.log (1+w)-w‖ ≤ ‖w‖^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (hw.trans_lt (by norm_num))).trans ?_
    rw [mul_div_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), one_mul, inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hshift : ‖(b:ℂ)-1/2‖ ≤ 2*B := by
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have hbase : ‖z+b-1/2‖ ≤ 2*‖z‖ := by
    rw [add_sub_assoc]
    exact (norm_add_le _ _).trans (by linarith)
  rw [hmodel]
  calc
    _ ≤ ‖z+b-1/2‖*‖Complex.log (1+w)-w‖ + ‖(b:ℂ)-1/2‖*‖w‖ := by
      rw [← Complex.norm_mul, ← Complex.norm_mul]
      exact norm_add_le _ _
    _ ≤ (2*‖z‖)*(B/‖z‖)^2+(2*B)*(B/‖z‖) := by
      gcongr
      exact hnorm.trans (by gcongr)
    _ = _ := by field_simp; ring

private theorem norm_add_nonneg_real {z : ℂ} {b : ℝ} (hz : 0 ≤ z.re) (hb : 0 ≤ b) :
    ‖z‖ ≤ ‖z+b‖ := by
  have h : ‖z‖^2 ≤ ‖z+b‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hz hb]
  nlinarith [norm_nonneg z, norm_nonneg (z+(b:ℂ)), sq_nonneg (‖z+(b:ℂ)‖-‖z‖)]

theorem complexGamma_ratio_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re →
      ‖Complex.Gamma z / Complex.Gamma (z+b)‖ ≤ C*‖z‖^(-b) := by
  obtain ⟨C,hC,hGamma⟩ := complexStirling
  let K := Metric.closedBall (0:ℂ) 2 ∩ {z : ℂ | a ≤ z.re}
  have hK : IsCompact K := (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hcont : ContinuousOn (fun z : ℂ => (Complex.Gamma z/Complex.Gamma (z+b))*((‖z‖^b:ℝ):ℂ)) K := by
    intro z hz
    have hp : 0 < z.re := ha.trans_le hz.2
    have hq : 0 < (z+(b:ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have hg (u : ℂ) (hu : 0 < u.re) : ContinuousAt Complex.Gamma u := by
      apply Complex.continuousAt_Gamma
      intro m hm
      have hr : u.re = -(m:ℝ) := by rw [hm, Complex.neg_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hadd : ContinuousAt (fun w : ℂ => w + (b:ℂ)) z := (continuous_add_const _).continuousAt
    have hden : ContinuousAt (fun w : ℂ => Complex.Gamma (w + (b:ℂ))) z :=
      ContinuousAt.comp' (f := fun w : ℂ => w + (b:ℂ)) (hg (z+b) hq) hadd
    have hdiv := (hg z hp).div hden (Complex.Gamma_ne_zero_of_re_pos hq)
    have hpow : Continuous (fun z : ℂ => ((‖z‖^b:ℝ):ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr hb))
    exact (hdiv.mul hpow.continuousAt).continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max D (Real.exp 10), (Real.exp_pos _).trans_le (le_max_right _ _), fun z hz => ?_⟩
  have hz₀ : 0 < z.re := ha.trans_le hz
  have hz₁ : 0 < ‖z‖ := hz₀.trans_le (Complex.re_le_norm z)
  have hz₂ : 0 < (z+(b:ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  by_cases h : ‖z‖ ≤ 2
  · have hk : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using h,hz⟩
    have hm := (hD z hk).trans (le_max_left D (Real.exp 10))
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hm
    rw [Real.rpow_neg hz₁.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hm
  · have h₂ : 2 ≤ ‖z‖ := (lt_of_not_ge h).le
    have h₃ := h₂.trans (norm_add_nonneg_real hz₀.le hb)
    have hR := stirlingRemainder_bound hz₀ h₂
    have hT := stirlingRemainder_bound hz₂ h₃
    have hS := norm_stirlingLog_shift_error (b := b) hz₀.le (by simpa only [abs_of_nonneg hb] using hb')
      (le_refl (1:ℝ)) (by norm_num; exact h₂)
    let E := -(stirlingLog (z+b)-stirlingLog z-(b:ℂ)*Complex.log z)+stirlingRemainder z-stirlingRemainder (z+b)
    have hE : E.re ≤ 10 := by
      have he₁ : 4/(‖z‖-1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      have he₂ : 4/(‖z+(b:ℂ)‖-1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      have he₃ : 4*1^2/‖z‖ ≤ 2 := by rw [div_le_iff₀ hz₁]; nlinarith
      unfold E
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re]
      have he₄ := Complex.re_le_norm (-(stirlingLog (z+b)-stirlingLog z-(b:ℂ)*Complex.log z))
      simp only [norm_neg, Complex.neg_re, Complex.sub_re] at he₄
      have he₅ := Complex.re_le_norm (-(stirlingRemainder (z+b)))
      rw [norm_neg, Complex.neg_re] at he₅
      linarith [Complex.re_le_norm (stirlingRemainder z)]
    have he : stirlingLog z+stirlingRemainder z-(stirlingLog (z+b)+stirlingRemainder (z+b)) =
        -(b:ℂ)*Complex.log z+E := by unfold E; ring
    rw [hGamma z hz₀, hGamma (z+b) hz₂, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hC.ne'),
      ← Complex.exp_sub, he, Complex.exp_add, Complex.norm_mul, Complex.norm_exp, Complex.norm_exp]
    have ht : Real.exp ((-(b:ℂ)*Complex.log z).re) = ‖z‖^(-b) := by
      rw [Real.rpow_def_of_pos hz₁]
      congr 1
      simp [Complex.mul_re, Complex.neg_re, Complex.log_re]
      ring
    rw [ht, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hE).trans (le_max_right _ _)) (by positivity)

end Selberg
