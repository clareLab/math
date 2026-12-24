module

public import SelbergOrthogonality.GapTwo.StdTiltKernel

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

def sStrip (S : ℝ) : Set ℂ := Metric.ball 0 S ∩ {s : ℂ | s.re < 3/2}

theorem isOpen_sStrip (S : ℝ) : IsOpen (sStrip S) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)

theorem sStrip_bound {S : ℝ} {s : ℂ} (hs : s ∈ sStrip S) : ‖s‖ ≤ S ∧ s.re ≤ 3/2 := by
  exact ⟨by simpa [Metric.mem_ball,dist_zero_right] using (Metric.mem_ball.mp hs.1).le,hs.2.le⟩

theorem slope_abs_le (τ u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |u*tilt τ| ≤ 1/4 := by
  rw [abs_mul,abs_of_nonneg hu.1,abs_tilt]
  linarith [hu.2]

theorem poly_upLine {B V τ u t : ℝ} (hB : 0 ≤ B) (hV : 9 ≤ V) (ht : V ≤ t) (hu : u ∈ Icc (0:ℝ) 1) :
    ‖upLine V (u*tilt τ) t‖ ^ B ≤ 2^B * (1+|t|)^B := by
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hB
  have h := upLine_norm hV (slope_abs_le τ u hu) ht
  linarith [le_abs_self t]

theorem tilt_lower_bound (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (S : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π/2) :
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V ≥ V₀, ∃ b : ℝ → ℝ, Integrable b ∧ (∀ t, 0 ≤ b t) ∧
      ∀ n s Δ t, s ∈ sStrip S → ‖Δ‖ ≤ r → t ≤ V →
        ‖psiW A α Δ n s (wline t)‖ ≤ eN A α n * b t := by
  obtain ⟨C₀,hC₀,h⟩ := phi_bounds A hθ hd hd2 hα
  obtain ⟨V₀,M,B,hV₀,hM,hB,h'⟩ := h S
  refine ⟨V₀,hV₀,fun V hV => ?_⟩
  have hcomp : IsCompact ((Metric.closedBall (0 : ℂ) S ∩ {s : ℂ | s.re ≤ 3/2}) ×ˢ Icc (-V) V) :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_re continuous_const)).prod isCompact_Icc
  obtain ⟨Mm,hMm⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_phi A hd hd2 α).mono fun p hp => hp.1.2)
  set M' := max M (max Mm 0) with hM'
  have hM'0 : 0 ≤ M' := hM.trans (le_max_left _ _)
  set b := fun t : ℝ => Real.exp (|cLine| * r) *
      (M' * Real.exp (r*V + (π/2)*V) * Real.exp (-(π/2*|t|)) +
        M' * ((1+|t|)^B * Real.exp (-(π/2*|t|)))) with hb
  refine ⟨b, ?_, fun t => by rw [hb]; positivity, fun n s Δ t hs hΔ ht => ?_⟩
  · apply Integrable.const_mul
    apply Integrable.add
    · exact (std_integrable_exp_neg_abs (by positivity : 0 < π/2)).const_mul _
    · exact (std_integrable_poly_exp (B:=B) (by positivity : 0 < π/2)).const_mul _
  obtain ⟨h1,h2,h3,h4⟩ := h' s (sStrip_bound hs).1 (sStrip_bound hs).2
  have hE : (wline t).re * (realTau A α n-Δ.re)+(wline t).im*Δ.im ≤ cLine*realTau A α n + |cLine| *r+r*|t| := by
    rw [wline_re,wline_im]
    have hDre := (abs_re_le_norm Δ).trans hΔ
    have hDim := (abs_im_le_norm Δ).trans hΔ
    have hR : -(cLine*Δ.re) ≤ |cLine| *r := (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
    have hI : t*Δ.im ≤ |t| *r := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  have hEN : Real.exp (cLine*realTau A α n) = eN A α n := by unfold eN realTau; congr 1; ring
  have hE' := Real.exp_le_exp.mpr hE
  rw [Real.exp_add (cLine*realTau A α n + |cLine| * r) (r * |t|),
    Real.exp_add (cLine*realTau A α n) (|cLine| * r),hEN] at hE'
  have hNorm : ‖psiW A α Δ n s (wline t)‖ ≤ eN A α n * Real.exp (|cLine| *r) *
      (‖PhiK A α s (wline t)‖ * Real.exp (r*|t|)) := by
    rw [psiW_norm]
    calc _ ≤ ‖PhiK A α s (wline t)‖ * (eN A α n * Real.exp (|cLine| *r) * Real.exp (r*|t|)) :=
          mul_le_mul_of_nonneg_left hE' (norm_nonneg _)
      _ = _ := by ring
  rw [hb]
  rw [← mul_assoc]
  refine hNorm.trans (mul_le_mul_of_nonneg_left ?_ (by unfold eN; positivity))
  by_cases htv : |t| ≤ V
  · have hbmid := hMm (s,t) ⟨⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (sStrip_bound hs).1),(sStrip_bound hs).2⟩,abs_le.mp htv⟩
    have hMmid : ‖PhiK A α s (wline t)‖ ≤ M' := hbmid.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hE₂ : Real.exp (r*|t|) ≤ Real.exp (r*V+(π/2)*V)*Real.exp (-(π/2*|t|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left htv hr.le,
        mul_le_mul_of_nonneg_left htv (by positivity : 0 ≤ π/2)]
    have := mul_le_mul hMmid hE₂ (by positivity) hM'0
    refine this.trans ?_
    rw [← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have htV : t ≤ -V₀ := by
      have hp : t < -V := by
        by_contra hh
        push Not at hh
        exact htv (abs_le.mpr ⟨hh,ht⟩)
      linarith
    have hMlow := h2 t htV
    have hMlow' : ‖PhiK A α s (wline t)‖ ≤ M' * Real.exp (-(π*|t|))*(1+|t|)^B := hMlow.trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ (M' * Real.exp (-(π*|t|))*(1+|t|)^B) * Real.exp (r*|t|) :=
        mul_le_mul_of_nonneg_right hMlow' (by positivity)
      _ = M' * ((1+|t|)^B * Real.exp ((r-π)*|t|)) := by rw [sub_mul,sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ M' * ((1+|t|)^B * Real.exp (-(π/2*|t|))) := by
        gcongr
        nlinarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

def tube (z₀ : ℂ) (r : ℝ) : Set ℂ := ⋃ t : ℝ, ⋃ (_ : 0 ≤ t), Metric.ball (z₀ + (t:ℂ)) r

end Selberg.GapTwo.Std
