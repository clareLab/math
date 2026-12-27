module

public import SelbergOrthogonality.GapTwo.StdTiltIntegral
public import SelbergOrthogonality.GapTwo.StdSmoothDomain

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

def tiltTerm (a : Coeff) (A : Archimedean) (α V : ℝ) (n : ℕ) (s Δ : ℂ) : ℂ :=
  if a n = 0 then 0 else conj (a n) * (n:ℂ)^(s-1) * tiltPiece A α V n s Δ

theorem tiltTerm_bound {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) (hd2 : A.degree < 2) {α V K S r : ℝ} (hK : 0 ≤ K)
    (hB : ∀ n : ℕ, a n ≠ 0 → ∀ s∈sStrip S, ∀ Δ∈Metric.ball 0 r, ‖tiltPiece A α V n s Δ‖ ≤ K*eN A α n) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n s Δ, s∈sStrip S → Δ∈Metric.ball 0 r → ‖tiltTerm a A α V n s Δ‖ ≤ u n := by
  set σ := -(1/2) - cLine/A.degree with hσ
  have hσ1 : 1 < σ := by
    rw [hσ,cLine]
    have h := (lt_div_iff₀ hd).2 (by linarith : 9/4*A.degree < 9/2)
    ring_nf at h ⊢
    linarith
  set E₀ := Real.exp (-(cLine/A.degree * Real.log (nAlpha A α))) with hE₀
  have hsum := summable_norm_term h (s:=(σ:ℂ)) (by simpa using hσ1)
  refine ⟨fun n => ‖LSeries.term a σ n‖ * K * E₀,(hsum.mul_right K).mul_right E₀,fun n s Δ hs hΔ => ?_⟩
  by_cases ha : a n = 0
  · simp [tiltTerm,ha]
    positivity
  have hn0 : n ≠ 0 := by rintro rfl; exact ha (by simp)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hpow : (n:ℝ)^(s-1).re * eN A α n ≤ E₀/(n:ℝ)^σ := by
    have h1 : (n:ℝ)^(s-1).re * eN A α n = (n:ℝ)^((s-1).re+cLine/A.degree)*E₀ := by
      rw [eN_eq A α hn0,← mul_assoc,← Real.rpow_add hn']
    have h2 : E₀/(n:ℝ)^σ = (n:ℝ)^(-σ)*E₀ := by rw [Real.rpow_neg hn'.le,div_eq_mul_inv,mul_comm]
    rw [h1,h2]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
    simp only [sub_re,one_re,hσ]
    linarith [(sStrip_bound hs).2]
  unfold tiltTerm
  rw [ite_eq_right ha,norm_mul,norm_mul,norm_conj,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
  simp only [LSeries.norm_term_eq,hn0,↓reduceIte,ofReal_re]
  calc _ ≤ ‖a n‖ * (n:ℝ)^(s-1).re * (K*eN A α n) := mul_le_mul_of_nonneg_left (hB n ha s hs Δ hΔ) (by positivity)
    _ = ‖a n‖ * K * ((n:ℝ)^(s-1).re*eN A α n) := by ring
    _ ≤ ‖a n‖ * K * (E₀/(n:ℝ)^σ) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

theorem tiltTerm_diff_s {a : Coeff} {A : Archimedean} {α V S r : ℝ}
    (hD : ∀ n, a n ≠ 0 → ∀ Δ∈Metric.ball 0 r, DifferentiableOn ℂ (fun s => tiltPiece A α V n s Δ) (sStrip S))
    (n : ℕ) {Δ : ℂ} (hΔ : Δ∈Metric.ball 0 r) : DifferentiableOn ℂ (fun s => tiltTerm a A α V n s Δ) (sStrip S) := by
  unfold tiltTerm
  split_ifs with ha
  · exact differentiableOn_const _
  · have hn0 : n ≠ 0 := by rintro rfl; exact ha (by simp)
    exact ((differentiableOn_id.sub_const 1).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0)) |>.const_mul _).mul (hD n ha Δ hΔ)

theorem tiltTerm_diff_delta {a : Coeff} {A : Archimedean} {α V S r : ℝ}
    (hD : ∀ n, a n ≠ 0 → ∀ s∈sStrip S, DifferentiableOn ℂ (tiltPiece A α V n s) (Metric.ball 0 r))
    (n : ℕ) {s : ℂ} (hs : s∈sStrip S) : DifferentiableOn ℂ (tiltTerm a A α V n s) (Metric.ball 0 r) := by
  unfold tiltTerm
  split_ifs with ha
  · exact differentiableOn_const _
  · exact (hD n ha s hs).const_mul _

def zParam (α : ℝ) (Δ : ℂ) : ℂ := Complex.exp (Lal α+Δ)

theorem zParam_log {α : ℝ} (hα : 0 < α) {Δ : ℂ} (hΔ : ‖Δ‖ < π/2) : Complex.log (zParam α Δ)-Lal α = Δ := by
  have hL : (Lal α).im = π/2 := by
    rw [Lal,log_two_pi_alpha_I hα]
    simp
  unfold zParam
  rw [Complex.log_exp]
  · ring
  · rw [add_im,hL]
    linarith [abs_im_le_norm Δ,neg_abs_le Δ.im,pi_pos]
  · rw [add_im,hL]
    linarith [abs_im_le_norm Δ,le_abs_self Δ.im]

theorem zParam_eq {α : ℝ} (hα : 0 < α) (Δ : ℂ) : zParam α Δ = (2*π*α*I) * Complex.exp Δ := by
  unfold zParam Lal
  rw [Complex.exp_add,Complex.exp_log]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')) (ofReal_ne_zero.mpr hα.ne')) I_ne_zero

theorem zParam_right {α : ℝ} (hα : 0 < α) {Δ : ℂ} (hΔ : ‖Δ‖ < π/2) (hIm : Δ.im < 0) :
    0 < (zParam α Δ).re ∧ 0 < (zParam α Δ).im := by
  have h1 : -(π/2) < Δ.im := by linarith [abs_im_le_norm Δ,neg_abs_le Δ.im]
  have hc := Real.cos_pos_of_mem_Ioo ⟨h1,show Δ.im < π/2 by linarith [pi_pos]⟩
  have hs := Real.sin_neg_of_neg_of_neg_pi_lt hIm (by linarith [pi_pos] : -π < Δ.im)
  rw [zParam_eq hα]
  have he : (2*π*α*I:ℂ) = ((2*π*α:ℝ):ℂ)*I := by push_cast; ring
  rw [he]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,zero_sub,mul_one,
    exp_re,exp_im,zero_add,add_zero]
  constructor
  · exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (Real.exp_pos _) hs))
  · positivity

def localTilt (a : Coeff) (A : Archimedean) (g : ℂ → ℂ) (α V : ℝ) (s Δ : ℂ) : ℂ :=
    polyP A g (zParam α Δ) s + (1/(2*π):ℂ)*(A.root * ∑' n, tiltTerm a A α V n s Δ)

theorem convex_sStrip (S : ℝ) : Convex ℝ (sStrip S) := (convex_ball _ _).inter (convex_halfSpace_re_lt _)

theorem localTilt_extension {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (hspec : ¬ Spec a A α) {S : ℝ} (hS : 3 < S) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ π/2 ∧ 0 ≤ C ∧ ∃ H : ℂ → ℂ → ℂ,
      (∀ Δ∈Metric.ball 0 r, DifferentiableOn ℂ (fun s => H s Δ) (sStrip S)) ∧
      (∀ s∈sStrip S, DifferentiableOn ℂ (H s) (Metric.ball 0 r)) ∧
      (∀ s∈sStrip S, ∀ Δ∈Metric.ball 0 r, ‖H s Δ‖ ≤ C) ∧
      (∀ s∈sStrip S, ∀ Δ∈Metric.ball 0 r, Δ.im<0 → H s Δ = smTw a A (zParam α Δ) s) := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨ε,hε,hgap⟩ := log_nAlpha_gap A hα hd hspec
  have hgap' : ∀ n, a n ≠ 0 → ε ≤ |realTau A α n| := by
    intro n hn
    rw [realTau,abs_div,abs_of_pos hd]
    exact hgap n hn
  obtain ⟨V,r,K,hV,hr,hrπ,hK,hD⟩ := tiltPiece_data A hθ hd hd2 hα S hε
  obtain ⟨u,hu,hub⟩ := tiltTerm_bound h hd hd2 hK (fun n hn => (hD n (hgap' n hn)).2.2.1)
  set H := localTilt a A g α V with hH
  have hH_s : ∀ Δ∈Metric.ball 0 r, DifferentiableOn ℂ (fun s => H s Δ) (sStrip S) := by
    intro Δ hΔ
    unfold H localTilt
    refine DifferentiableOn.add ?_ (DifferentiableOn.const_mul (DifferentiableOn.const_mul ?_ _) _)
    · unfold polyP
      exact DifferentiableOn.fun_sum fun k _ => (h.entire.comp_differentiableOn (by fun_prop)).const_mul _
    · exact Complex.differentiableOn_tsum_of_summable_norm hu (fun n => tiltTerm_diff_s
        (fun n hn => (hD n (hgap' n hn)).1) n hΔ) (isOpen_sStrip S) (fun n s hs => hub n s Δ hs hΔ)
  have hH_D : ∀ s∈sStrip S, DifferentiableOn ℂ (H s) (Metric.ball 0 r) := by
    intro s hs
    unfold H localTilt
    refine DifferentiableOn.add ?_ (DifferentiableOn.const_mul (DifferentiableOn.const_mul ?_ _) _)
    · unfold polyP zParam
      exact DifferentiableOn.fun_sum fun k _ => by fun_prop
    · exact Complex.differentiableOn_tsum_of_summable_norm hu (fun n => tiltTerm_diff_delta
        (fun n hn => (hD n (hgap' n hn)).2.1) n hs) Metric.isOpen_ball (fun n Δ hΔ => hub n s Δ hs hΔ)
  have hPcont : Continuous (fun p : ℂ × ℂ => polyP A g (zParam α p.2) p.1) := by
    unfold polyP zParam
    refine continuous_finsetSum _ fun k _ => ?_
    exact (by fun_prop : Continuous (fun p : ℂ × ℂ => (-Complex.exp (Lal α+p.2))^k / (k.factorial:ℂ))).mul
      (h.entire.continuous.comp (by fun_prop))
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) S).prod (isCompact_closedBall (0:ℂ) r)).exists_bound_of_continuousOn hPcont.continuousOn
  set C := max M 0 + ‖(1/(2*π):ℂ)‖ * ‖A.root‖ * ∑' n, u n with hC
  have hu0 : ∀ n, 0≤u n := by
    intro n
    have h0 : (0:ℂ)∈sStrip S := by
      refine ⟨?_,by norm_num⟩
      rw [Metric.mem_ball,dist_self]
      linarith
    exact (norm_nonneg _).trans (hub n 0 0 h0 (Metric.mem_ball_self hr))
  have hC0 : 0 ≤ C := add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (tsum_nonneg hu0))
  refine ⟨r,C,hr,hrπ,hC0,H,hH_s,hH_D,fun s hs Δ hΔ => ?_,fun s hs Δ hΔ hIm => ?_⟩
  · have hbP := hM (s,Δ) ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (sStrip_bound hs).1),Metric.ball_subset_closedBall hΔ⟩
    have hs' : Summable fun n => ‖tiltTerm a A α V n s Δ‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hub n s Δ hs hΔ) hu
    unfold H localTilt
    have hsbd := (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (fun n => hub n s Δ hs hΔ) hs' hu)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (hbP.trans (le_max_left _ _)) (by rw [mul_assoc]; gcongr)
  · have hΔ' : ‖Δ‖ < π/2 := (by simpa [dist_zero_right] using (Metric.mem_ball.mp hΔ).trans_le hrπ)
    obtain ⟨hz,hzi⟩ := zParam_right hα hΔ' hIm
    have hEq : ∀ s∈sStrip S, 1<s.re → |s.im|<1 → ‖s‖≤3 → H s Δ = smTw a A (zParam α Δ) s := by
      intro s hs hs1 hsIm hsN
      have hbox : s∈boxS A := by
        refine ⟨⟨hs1,?_⟩,hsIm⟩
        show s.re<2+5/A.degree
        have := (sStrip_bound hs).2
        have : 0 < 5/A.degree := by positivity
        linarith
      have hfe := fe_expand h hθ hd1 hd2 hα hz hzi hs1 (sStrip_bound hs).2 hsN
      have hsm := smooth_box h ha hd1 hz hbox
      rw [hfe,zParam_log hα hΔ'] at hsm
      unfold H localTilt
      rw [hsm]
      congr 3
      refine tsum_congr fun n => ?_
      unfold tiltTerm
      by_cases hn : a n = 0
      · simp [hn]
      · rw [ite_eq_right hn,(hD n (hgap' n hn)).2.2.2 s hs Δ hΔ hIm]
    have hSopen := isOpen_sStrip S
    have hGd := (smTw_entire_s h hd hz).differentiableOn (s:=sStrip S)
    set s₁ : ℂ := ((5/4:ℝ):ℂ) with hs₁
    have hs₁S : s₁∈sStrip S := by
      constructor
      · rw [Metric.mem_ball,dist_zero_right,hs₁,norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
        linarith
      · change s₁.re < 3/2
        rw [hs₁,ofReal_re]
        norm_num
    have hev : (fun s => H s Δ) =ᶠ[𝓝 s₁] smTw a A (zParam α Δ) := by
      have ho : IsOpen (sStrip S ∩ {s : ℂ | 1<s.re} ∩ {s : ℂ | |s.im|<1} ∩ Metric.ball 0 3) :=
        ((hSopen.inter (isOpen_lt continuous_const continuous_re)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)).inter Metric.isOpen_ball
      have hmem : s₁ ∈ sStrip S ∩ {s : ℂ | 1<s.re} ∩ {s : ℂ | |s.im|<1} ∩ Metric.ball 0 3 := by
        refine ⟨⟨⟨hs₁S,?_⟩,?_⟩,?_⟩
        · change 1<s₁.re; rw [hs₁,ofReal_re]; norm_num
        · change |s₁.im|<1; rw [hs₁,ofReal_im,abs_zero]; norm_num
        · rw [Metric.mem_ball,dist_zero_right,hs₁,norm_real,Real.norm_eq_abs]; norm_num
      filter_upwards [ho.mem_nhds hmem] with w hw
      exact hEq w hw.1.1.1 hw.1.1.2 hw.1.2 (by simpa [dist_zero_right] using (Metric.mem_ball.mp hw.2).le)
    exact (hH_s Δ hΔ |>.analyticOnNhd hSopen).eqOn_of_preconnected_of_eventuallyEq (hGd.analyticOnNhd hSopen)
      (convex_sStrip S).isPreconnected hs₁S hev hs

end Selberg.GapTwo.Std
