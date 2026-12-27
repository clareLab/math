module

public import SelbergOrthogonality.GapTwo.StdLocalParam
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

def logShift (α : ℝ) (z : ℂ) : ℂ := Complex.log z - Lal α

theorem logShift_im_neg {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) : (logShift α z).im < 0 := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [logShift,sub_im,log_im,Lal,log_two_pi_alpha_I hα]
  simp
  linarith [le_abs_self z.arg]

theorem logShift_inv {α : ℝ} {z : ℂ} (hz : z ≠ 0) : zParam α (logShift α z) = z := by
  unfold zParam logShift
  rw [show Lal α+(Complex.log z-Lal α) = Complex.log z by ring,Complex.exp_log hz]

theorem tube_subset {z : ℂ} (hz : z.re=0) {R : ℝ} (hR : 0<R) :
    tube z (R/4) ⊆ Metric.ball z R ∪ {w : ℂ | 0<w.re} := by
  intro w hw
  obtain ⟨t,ht,hw⟩ := by simpa only [tube,Set.mem_iUnion] using hw
  have hdist := Metric.mem_ball.mp hw
  rw [dist_eq_norm] at hdist
  by_cases ht' : t < R/2
  · left
    rw [Metric.mem_ball,dist_eq_norm]
    have h := norm_add_le (w-(z+t)) (t:ℂ)
    rw [show w-(z+t)+(t:ℂ)=w-z by ring,norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at h
    linarith
  · right
    have hRe := abs_re_le_norm (w-(z+t))
    simp only [sub_re,add_re,ofReal_re,hz,zero_add] at hRe
    show 0<w.re
    linarith [neg_abs_le (w.re-t)]

theorem localTube_extension {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (hspec : ¬ Spec a A α) {S : ℝ} (hS : 3 < S) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∃ H : ℂ → ℂ → ℂ,
      (∀ z∈tube (2*π*α*I) r, DifferentiableOn ℂ (fun s => H s z) (sStrip S)) ∧
      (∀ s∈sStrip S, DifferentiableOn ℂ (H s) (tube (2*π*α*I) r)) ∧
      (∀ s∈sStrip S, ∀ (t : ℝ), 0 ≤ t → ∀ z∈Metric.ball ((2*π*α*I)+(t:ℂ)) r, ‖H s z‖ ≤ C*Real.exp (-t/2)) ∧
      (∀ s∈sStrip S, ∀ z∈tube (2*π*α*I) r, 0<z.re → H s z = smTw a A z s) := by
  classical
  have hd : 0 < A.degree := by linarith
  obtain ⟨r,C,hr,hrπ,hC,H₀,hDs,hDD,hB,hEq⟩ := localTilt_extension h ha hθ hd1 hd2 hα hspec hS
  set z₀ : ℂ := 2*π*α*I with hz₀
  have hz₀re : z₀.re=0 := by simp [hz₀,mul_re,mul_im]
  have hz₀im : 0 < z₀.im := by simp [hz₀,mul_re,mul_im]; positivity
  have hz₀slit : z₀∈slitPlane := by rw [mem_slitPlane_iff]; exact Or.inr hz₀im.ne'
  have hlog0 : logShift α z₀ = 0 := by simp [logShift,Lal,hz₀]
  have hlogC : ContinuousAt (logShift α) z₀ := (Complex.differentiableAt_log hz₀slit).continuousAt.sub continuousAt_const
  have hlogEv : ∀ᶠ z in 𝓝 z₀, logShift α z∈Metric.ball 0 r :=
    hlogC.eventually (by rw [hlog0]; exact Metric.ball_mem_nhds 0 hr)
  have hImEv : ∀ᶠ z : ℂ in 𝓝 z₀, 0<z.im := (isOpen_lt continuous_const continuous_im).mem_nhds hz₀im
  obtain ⟨R,hR,hRbd⟩ := Metric.eventually_nhds_iff_ball.1 (hlogEv.and hImEv)
  have hRslit : ∀ z∈Metric.ball z₀ R, z∈slitPlane := fun z hz => mem_slitPlane_iff.mpr (Or.inr ((hRbd z hz).2.ne'))
  have hlogD : DifferentiableOn ℂ (logShift α) (Metric.ball z₀ R) := fun z hz =>
    ((Complex.differentiableAt_log (hRslit z hz)).sub_const _).differentiableWithinAt
  set Hloc := fun s z => H₀ s (logShift α z) with hHloc
  have hlocEq : ∀ s∈sStrip S, ∀ z∈Metric.ball z₀ R, 0<z.re → Hloc s z = smTw a A z s := by
    intro s hs z hz hzr
    have hzne : z ≠ 0 := by intro he; rw [he,zero_re] at hzr; linarith
    change H₀ s (logShift α z) = smTw a A z s
    rw [hEq s hs _ (hRbd z hz).1 (logShift_im_neg hα hzr),logShift_inv hzne]
  obtain ⟨C',hC',hB'⟩ := smTw_series_bound h hd (S:=S) (η:=R/4) (by linarith) (by positivity)
  set r' := R/4 with hr'
  have hr'0 : 0<r' := by positivity
  set H := fun s z => if z∈Metric.ball z₀ R then Hloc s z else smTw a A z s with hH
  have hHeqR : ∀ s∈sStrip S, ∀ z : ℂ, 0<z.re → H s z = smTw a A z s := by
    intro s hs z hz
    change (if z∈Metric.ball z₀ R then Hloc s z else smTw a A z s) = _
    split_ifs with hmem
    · exact hlocEq s hs z hmem hz
    · rfl
  have hBallH : ∀ s : ℂ, ∀ z∈Metric.ball z₀ R, H s z = Hloc s z := fun s z hz => by
    change (if z∈Metric.ball z₀ R then Hloc s z else smTw a A z s) = _
    exact ite_eq_left hz
  set C'' := C*Real.exp ((R+r')/2) + C'*Real.exp (r'/2)+1 with hC''
  refine ⟨r',C'',hr'0,by positivity,H, ?_, ?_, ?_, fun s hs z _ hz => hHeqR s hs z hz⟩
  · intro z hz
    rcases tube_subset hz₀re hR hz with hball | hright
    · exact (hDs _ (hRbd z hball).1).congr (fun s _ => (hBallH s z hball))
    · exact (smTw_entire_s h hd hright).differentiableOn.congr (fun s hs => hHeqR s hs z hright)
  · intro s hs z hz
    rcases tube_subset hz₀re hR hz with hball | hright
    · have hlocD : DifferentiableOn ℂ (Hloc s) (Metric.ball z₀ R) :=
        (hDD s hs).comp hlogD (fun z hz => (hRbd z hz).1)
      have hHdiff := hlocD.congr (fun z hz => hBallH s z hz)
      exact (hHdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).differentiableWithinAt
    · have hHdiff := (smTw_diff_z h hd s).congr (fun z hz => hHeqR s hs z hz)
      exact (hHdiff.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hright)).differentiableWithinAt
  · intro s hs t ht z hz
    have hdist := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hdist
    have hRe := abs_re_le_norm (z-(z₀+t))
    simp only [sub_re,add_re,ofReal_re,hz₀re,zero_add] at hRe
    have hzr : t-r'≤z.re := by linarith [neg_abs_le (z.re-t)]
    by_cases hzBall : z ∈ Metric.ball z₀ R
    · have ht' : t ≤ R+r' := by
        have ht' := norm_add_le (z₀+t-z) (z-z₀)
        rw [show z₀+(t:ℂ)-z+(z-z₀)=t by ring,norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
          ← norm_neg (z₀+t-z),neg_sub] at ht'
        have hz' := Metric.mem_ball.mp hzBall
        rw [dist_eq_norm] at hz'
        linarith
      rw [hBallH s z hzBall]
      have hbound := hB s hs _ (hRbd z hzBall).1
      refine hbound.trans ?_
      have hE : 1 ≤ Real.exp ((R+r')/2)*Real.exp (-t/2) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc C ≤ C*(Real.exp ((R+r')/2)*Real.exp (-t/2)) := le_mul_of_one_le_right hC hE
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (show C*Real.exp ((R+r')/2) ≤ C'' by rw [hC'']; linarith [mul_nonneg hC' (Real.exp_pos (r'/2)).le]) (by positivity)
    · have ht' : R≤t+r' := by
        have hnorm := norm_add_le (z-(z₀+t)) (t:ℂ)
        rw [show z-(z₀+t)+(t:ℂ)=z-z₀ by ring,norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hnorm
        have hz' : R≤‖z-z₀‖ := by
          by_contra hh
          push Not at hh
          exact hzBall (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        linarith
      have hzη : R/4≤z.re := by linarith
      have hbound := hB' s z (sStrip_bound hs).1 hzη
      rw [hHeqR s hs z (by linarith)]
      refine hbound.trans ?_
      calc C' * Real.exp (-z.re/2) ≤ C' * Real.exp (r'/2) * Real.exp (-t/2) := by
            rw [mul_assoc,← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC'
        _ ≤ _ := mul_le_mul_of_nonneg_right (show C' * Real.exp (r'/2) ≤ C'' by rw [hC'']; linarith [mul_nonneg hC (Real.exp_pos ((R+r')/2)).le]) (by positivity)

end Selberg.GapTwo.Std
