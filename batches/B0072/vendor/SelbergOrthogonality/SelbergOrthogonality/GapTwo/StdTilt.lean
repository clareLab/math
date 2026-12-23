module

public import SelbergOrthogonality.GapTwo.StdSector
public import SelbergOrthogonality.GapTwo.StandardTwist
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology Interval ComplexConjugate

namespace Selberg.GapTwo.Std

def upLine (V a t : ℝ) : ℂ := wline t + (a * (t - V) : ℝ)

theorem upLine_re (V a t : ℝ) : (upLine V a t).re = cLine + a * (t - V) := by
  simp [upLine,wline_re]

theorem upLine_im (V a t : ℝ) : (upLine V a t).im = t := by simp [upLine,wline_im]

theorem upLine_base (V a : ℝ) : upLine V a V = wline V := by simp [upLine]

theorem hasDerivAt_upLine (V a t : ℝ) : HasDerivAt (upLine V a) ((a : ℂ) + I) t := by
  have := (hasDerivAt_wline t).add (((hasDerivAt_id t).sub_const V).const_mul a |>.ofReal_comp)
  convert this using 1
  · ext x; simp [upLine]
  · ring_nf

theorem continuous_upLine (V a : ℝ) : Continuous (upLine V a) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_upLine V a t).continuousAt

theorem upLine_sector {V a t : ℝ} (hV : 9 ≤ V) (ha : |a| ≤ 1 / 4) (ht : V ≤ t) :
    2 * |(upLine V a t).re| ≤ |(upLine V a t).im| := by
  rw [upLine_re,upLine_im,cLine,abs_of_nonneg (by linarith : 0 ≤ t)]
  have h := abs_add_le (-9 / 2 : ℝ) (a * (t-V))
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ t-V)] at h
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ t-V)]

theorem upLine_norm {V a t : ℝ} (hV : 9 ≤ V) (ha : |a| ≤ 1 / 4) (ht : V ≤ t) : ‖upLine V a t‖ ≤ 2 * t := by
  have h := upLine_sector hV ha ht
  have hb := norm_le_abs_re_add_abs_im (upLine V a t)
  rw [upLine_im,abs_of_nonneg (by linarith : 0 ≤ t)] at h hb
  linarith

theorem upper_deform {F : ℂ → ℂ} {L V a : ℝ} (hLV : L < V) (ha : |a| ≤ 1 / 4)
    (hF : DifferentiableOn ℂ F {w : ℂ | L < w.im})
    (h1 : IntegrableOn (fun t => F (wline t)) (Ioi V))
    (h2 : IntegrableOn (fun t => F (upLine V a t)) (Ioi V))
    (hTail : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u ∈ Icc (0:ℝ) 1,
      (t-V) * ‖F (upLine V (u*a) t)‖ ≤ ε) :
    ∫ t in Ioi V, F (wline t) = (1 + (a : ℂ) / I) * ∫ t in Ioi V, F (upLine V a t) := by
  have hseg : ∀ t : ℝ, V < t →
      (∫ x in V..t, F (wline x) * I) - (∫ x in V..t, F (upLine V a x) * ((a : ℂ)+I)) =
        -(∫ u in (0:ℝ)..1, F (upLine V (u*a) t) * ((a * (t-V) : ℝ) : ℂ)) := by
    intro t ht
    set U := Metric.ball (wline t) (t-L) with hU
    have hUsub : U ⊆ {w : ℂ | L < w.im} := by
      intro w hw
      have hd : ‖w - wline t‖ < t-L := by simpa [U,Metric.mem_ball,dist_eq_norm] using hw
      have h := abs_im_le_norm (w - wline t)
      rw [sub_im,wline_im] at h
      show L < w.im
      linarith [neg_abs_le (w.im-t)]
    have hwU : ∀ x ∈ Icc V t, wline x ∈ U := by
      intro x hx
      simp only [hU,Metric.mem_ball,dist_eq_norm]
      have he : wline x - wline t = ((x-t : ℝ) : ℂ) * I := by unfold wline; push_cast; ring
      rw [he,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.1]
    have hUpEnd : upLine V a t ∈ U := by
      simp only [hU,Metric.mem_ball,dist_eq_norm,upLine,add_sub_cancel_left,norm_real,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (by linarith : 0 ≤ t-V)]
      nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ t-V)]
    have hUpU : ∀ x ∈ Icc V t, upLine V a x ∈ U := by
      intro x hx
      have hc : Convex ℝ U := convex_ball _ _
      have hu : 0 ≤ (x-V)/(t-V) := div_nonneg (by linarith [hx.1]) (by linarith)
      have hu1 : (x-V)/(t-V) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx.2])
      have h := hc (hwU V ⟨le_rfl,ht.le⟩) hUpEnd (sub_nonneg.mpr hu1) hu (by ring : (1-(x-V)/(t-V))+(x-V)/(t-V)=1)
      convert h using 1
      simp only [upLine,wline,Complex.real_smul]
      push_cast
      have hcne : ((t:ℂ)-V) ≠ 0 := by exact_mod_cast (by linarith : t-V ≠ 0)
      field_simp [hcne]
      ring
    have hHorU : ∀ u ∈ Icc (0:ℝ) 1, upLine V (u*a) t ∈ U := by
      intro u hu
      have hc : Convex ℝ U := convex_ball _ _
      have h := hc (hwU t ⟨ht.le,le_rfl⟩) hUpEnd (sub_nonneg.mpr hu.2) hu.1 (by ring : (1-u)+u=1)
      convert h using 1
      simp only [upLine,Complex.real_smul]
      push_cast
      ring
    obtain ⟨P,hP⟩ := (hF.mono hUsub).isExactOn_ball
    have hFcont : ContinuousOn F U := (hF.mono hUsub).continuousOn
    have h1' : ∫ x in V..t, F (wline x) * I = P (wline t)-P (wline V) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (wline x)) (fun x hx => ?_) ?_
      · rw [Set.uIcc_of_le ht.le] at hx
        exact (hP _ (hwU x hx)).comp x (hasDerivAt_wline x)
      · rw [← Set.uIcc_of_le ht.le] at hwU
        exact (((hFcont.comp ((show Continuous wline by unfold wline; fun_prop).continuousOn) hwU).mul continuousOn_const)).intervalIntegrable
    have h2' : ∫ x in V..t, F (upLine V a x) * ((a : ℂ)+I) = P (upLine V a t)-P (upLine V a V) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (upLine V a x)) (fun x hx => ?_) ?_
      · rw [Set.uIcc_of_le ht.le] at hx
        exact (hP _ (hUpU x hx)).comp x (hasDerivAt_upLine V a x)
      · rw [← Set.uIcc_of_le ht.le] at hUpU
        exact ((hFcont.comp (continuous_upLine V a).continuousOn hUpU).mul continuousOn_const).intervalIntegrable
    have hHorDeriv : ∀ u : ℝ, HasDerivAt (fun x => upLine V (x*a) t) ((a * (t-V) : ℝ) : ℂ) u := by
      intro u
      unfold upLine
      convert (((hasDerivAt_id u).mul_const a).mul_const (t-V)).ofReal_comp.const_add (wline t) using 1
      all_goals simp [add_comm]
    have h3' : ∫ u in (0:ℝ)..1, F (upLine V (u*a) t) * ((a*(t-V) : ℝ):ℂ) =
        P (upLine V (1*a) t)-P (upLine V (0*a) t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P (upLine V (u*a) t)) (fun u hu => ?_) ?_
      · rw [Set.uIcc_of_le zero_le_one] at hu
        exact (hP _ (hHorU u hu)).comp u (hHorDeriv u)
      · rw [← Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hHorU
        exact ((hFcont.comp (fun u _ => (hHorDeriv u).continuousAt.continuousWithinAt) hHorU).mul continuousOn_const).intervalIntegrable
    rw [h1',h2',h3',upLine_base,one_mul,zero_mul]
    rw [show upLine V 0 t = wline t by simp [upLine] ]
    ring
  have hto1 := (intervalIntegral_tendsto_integral_Ioi V (h1.mul_const I) tendsto_id)
  have hto2 := (intervalIntegral_tendsto_integral_Ioi V (h2.mul_const ((a:ℂ)+I)) tendsto_id)
  have htoH : Tendsto (fun t : ℝ => -(∫ u in (0:ℝ)..1, F (upLine V (u*a) t) * ((a*(t-V):ℝ):ℂ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop V,hTail (ε/2) (by positivity)] with t ht hT
    rw [dist_zero_right,norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) (fun u hu => ?_)).trans_lt (by simp; linarith)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by linarith : 0 ≤ t-V)]
    have he := hT u ⟨hu.1.le,hu.2⟩
    have ha' : |a| ≤ 1 := by linarith
    calc ‖F (upLine V (u*a) t)‖ * (|a| *(t-V)) = ((t-V) * ‖F (upLine V (u*a) t)‖) * |a| := by ring
      _ ≤ ε/2 := (mul_le_of_le_one_right (by positivity) ha').trans he
  have hzero := tendsto_nhds_unique (hto1.sub hto2) (htoH.congr' (by
    filter_upwards [eventually_gt_atTop V] with t ht
    exact (hseg t ht).symm))
  rw [integral_mul_const,integral_mul_const] at hzero
  have hI : I ≠ 0 := I_ne_zero
  have key : (∫ t in Ioi V, F (wline t)) * I = (∫ t in Ioi V, F (upLine V a t)) * ((a:ℂ)+I) := sub_eq_zero.mp hzero
  apply (mul_left_cancel₀ hI)
  rw [mul_comm I _,key]
  field_simp
  ring

end Selberg.GapTwo.Std
