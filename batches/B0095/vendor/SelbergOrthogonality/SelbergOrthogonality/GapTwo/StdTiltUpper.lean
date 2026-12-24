module

public import SelbergOrthogonality.GapTwo.StdTiltBound

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

theorem tilt_upper_bound (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree)
    {α : ℝ} (hα : 0 < α) (S : ℝ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hsmall : r ≤ ε/16) :
    ∃ V₀ : ℝ, 9 ≤ V₀ ∧ ∀ V ≥ V₀, ∃ b : ℝ → ℝ, Integrable b ∧ (∀ t, 0 ≤ b t) ∧
      ∀ n s Δ t, s ∈ sStrip S → ε ≤ |realTau A α n| → ‖Δ‖ ≤ r → V ≤ t →
        ‖psiW A α Δ n s (upLine V (tilt (realTau A α n)) t)‖ ≤ eN A α n * b t := by
  obtain ⟨V₀,M,B,hV₀,hM,hB,h⟩ := phi_sector_bound A hθ hd hα S
  refine ⟨max V₀ 9,le_max_right _ _,fun V hV => ?_⟩
  have hV9 := (le_max_right V₀ (9:ℝ)).trans hV
  set C := M*2^B*Real.exp (|cLine| * r+r*V+ε/8*V) with hC
  set b := fun t : ℝ => C*((1+|t|)^B * Real.exp (-(ε/8*|t|))) with hb
  refine ⟨b,(std_integrable_poly_exp (B:=B) (by positivity)).const_mul _,fun t => by rw [hb,hC]; positivity,
    fun n s Δ t hs hGap hΔ ht => ?_⟩
  set τ := realTau A α n with hτ
  have hTilt := upLine_sector hV9 (le_of_eq (abs_tilt τ)) ht
  have hNorm := h s (upLine V (tilt τ) t) (sStrip_bound hs).1 hTilt (by rw [upLine_im]; exact (le_max_left _ _).trans (hV.trans ht))
  have hNorm' : ‖PhiK A α s (upLine V (tilt τ) t)‖ ≤ M*2^B*(1+|t|)^B := by
    have hp := poly_upLine hB hV9 ht (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) (τ:=τ)
    rw [one_mul] at hp
    exact hNorm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp hM)
  have hE := up_exp_bound hε hr hGap hsmall hΔ hV9 ht
  have hEN : Real.exp (cLine*τ) = eN A α n := by unfold eN; rw [hτ]; unfold realTau; congr 1; ring
  have hE' : Real.exp ((upLine V (tilt τ) t).re*(τ-Δ.re)+t*Δ.im) ≤
      eN A α n * Real.exp (|cLine| * r+r*V+ε/8*V) * Real.exp (-(ε/8*|t|)) := by
    have he := Real.exp_le_exp.mpr hE
    rw [← hEN,← Real.exp_add,← Real.exp_add]
    refine he.trans (le_of_eq ?_)
    congr 1
    rw [abs_of_nonneg (by linarith : 0 ≤ t)]
    ring
  rw [psiW_norm,upLine_im]
  calc _ ≤ (M*2^B*(1+|t|)^B) * (eN A α n * Real.exp (|cLine| * r+r*V+ε/8*V)*Real.exp (-(ε/8*|t|))) :=
      mul_le_mul hNorm' hE' (by positivity) (by positivity)
    _ = _ := by rw [hb,hC]; ring

theorem tilt_horizontal_bound (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree)
    {α : ℝ} (hα : 0 < α) (S : ℝ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hsmall : r ≤ ε/16) :
    ∃ V₀ : ℝ, 9 ≤ V₀ ∧ ∀ V ≥ V₀, ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ n s Δ t u, s ∈ sStrip S → ε ≤ |realTau A α n| → ‖Δ‖ ≤ r → V ≤ t → u ∈ Icc (0:ℝ) 1 →
        ‖psiW A α Δ n s (upLine V (u*tilt (realTau A α n)) t)‖ ≤
          eN A α n * M*(1+|t|)^B * Real.exp (t*Δ.im) := by
  obtain ⟨V₀,M,B,hV₀,hM,hB,h⟩ := phi_sector_bound A hθ hd hα S
  refine ⟨max V₀ 9,le_max_right _ _,fun V hV => ?_⟩
  have hV9 := (le_max_right V₀ (9:ℝ)).trans hV
  refine ⟨M*2^B*Real.exp (|cLine| * r),B,by positivity,hB,fun n s Δ t u hs hGap hΔ ht hu => ?_⟩
  set τ := realTau A α n with hτ
  have hTilt := upLine_sector hV9 (slope_abs_le τ u hu) ht
  have hNorm := h s (upLine V (u*tilt τ) t) (sStrip_bound hs).1 hTilt (by rw [upLine_im]; exact (le_max_left _ _).trans (hV.trans ht))
  have hNorm' : ‖PhiK A α s (upLine V (u*tilt τ) t)‖ ≤ M*2^B*(1+|t|)^B :=
    hNorm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (poly_upLine hB hV9 ht hu) hM)
  have hE := up_exp_bound_hor hε hr hGap hsmall hΔ hV9 ht hu
  have hEN : Real.exp (cLine*τ) = eN A α n := by unfold eN; rw [hτ]; unfold realTau; congr 1; ring
  have hE' : Real.exp ((upLine V (u*tilt τ) t).re*(τ-Δ.re)+t*Δ.im) ≤
      eN A α n * Real.exp (|cLine| * r) * Real.exp (t*Δ.im) := by
    rw [← hEN,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr hE
  rw [psiW_norm,upLine_im]
  calc _ ≤ (M*2^B*(1+|t|)^B)*(eN A α n * Real.exp (|cLine| * r)*Real.exp (t*Δ.im)) :=
    mul_le_mul hNorm' hE' (by positivity) (by positivity)
    _ = _ := by ring

end Selberg.GapTwo.Std
