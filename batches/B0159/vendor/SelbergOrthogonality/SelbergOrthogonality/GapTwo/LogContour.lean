module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval

namespace Selberg.GapTwo

theorem hasDerivAt_line {P : ℂ → ℂ} {F : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (F z) z) (c γ : ℂ)
    (t : ℝ) : HasDerivAt (fun t : ℝ => P (c + γ * t)) (F (c + γ * t) * γ) t := by
  have h1 : HasDerivAt (fun t : ℝ => c + γ * (t : ℂ)) γ t := by
    have := ((hasDerivAt_id (t : ℂ)).const_mul γ).const_add c
    simpa using this.comp_ofReal
  exact (hP _).comp t h1

theorem seg_integral {P F : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (F z) z) (hF : Continuous F)
    (c γ : ℂ) (a b : ℝ) :
    ∫ t in a..b, F (c + γ * t) * γ = P (c + γ * b) - P (c + γ * a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_line hP c γ t) ?_
  exact (by fun_prop : Continuous fun t : ℝ => F (c + γ * t) * γ).intervalIntegrable _ _

theorem vert_small {P F : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (F z) z) (hF : Continuous F)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (u : ℝ) {ε : ℝ} (hε : ∀ θ ∈ Icc θ₁ θ₂, ‖F (u + θ * I)‖ ≤ ε) :
    ‖P (u + θ₂ * I) - P (u + θ₁ * I)‖ ≤ ε * (θ₂ - θ₁) := by
  have h := seg_integral hP hF (u : ℂ) I θ₁ θ₂
  rw [show (u : ℂ) + I * θ₂ = u + θ₂ * I by ring, show (u : ℂ) + I * θ₁ = u + θ₁ * I by ring] at h
  rw [← h]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
    (f := fun t : ℝ => F (u + I * t) * I) (C := ε) (fun t ht => by
      rw [uIoc_of_le hθ] at ht
      rw [norm_mul, Complex.norm_I, mul_one, show (u : ℂ) + I * t = u + t * I by ring]
      exact hε t ⟨ht.1.le, ht.2⟩)
  rwa [abs_of_nonneg (by linarith)] at this

theorem left_tail {P F : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (F z) z) (hF : Continuous F)
    {θ₁ θ₂ a₁ a₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h1 : IntegrableOn (fun u : ℝ => F (u + θ₁ * I)) (Iic a₁))
    (h2 : IntegrableOn (fun u : ℝ => F (u + θ₂ * I)) (Iic a₂))
    (hdec : ∀ ε > 0, ∃ R : ℝ, ∀ u ≤ R, ∀ θ ∈ Icc θ₁ θ₂, ‖F (u + θ * I)‖ ≤ ε) :
    (∫ u in Iic a₁, F (u + θ₁ * I)) - ∫ u in Iic a₂, F (u + θ₂ * I) =
      P (a₁ + θ₁ * I) - P (a₂ + θ₂ * I) := by
  have t1 := intervalIntegral_tendsto_integral_Iic a₁ h1 tendsto_id
  have t2 := intervalIntegral_tendsto_integral_Iic a₂ h2 tendsto_id
  have hseg (θ a M : ℝ) : ∫ u in M..a, F (u + θ * I) = P (a + θ * I) - P (M + θ * I) := by
    have := seg_integral hP hF (θ * I) 1 M a
    simp only [one_mul, mul_one] at this
    simpa only [add_comm ((θ : ℂ) * I)] using this
  have hV : Tendsto (fun M : ℝ => P (M + θ₂ * I) - P (M + θ₁ * I)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < θ₂ - θ₁ + 1 := by linarith
    obtain ⟨R, hR⟩ := hdec (ε / (θ₂ - θ₁ + 1)) (by positivity)
    filter_upwards [eventually_le_atBot R] with M hM
    rw [dist_zero_right]
    refine (vert_small hP hF hθ M (hR M hM)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have key : Tendsto (fun M : ℝ => (∫ u in M..a₁, F (u + θ₁ * I)) - ∫ u in M..a₂, F (u + θ₂ * I))
      atBot (𝓝 (P (a₁ + θ₁ * I) - P (a₂ + θ₂ * I))) := by
    have := hV.const_add (P (a₁ + θ₁ * I) - P (a₂ + θ₂ * I))
    rw [add_zero] at this
    refine this.congr fun M => ?_
    rw [hseg, hseg]
    ring
  exact tendsto_nhds_unique (t1.sub t2) key

theorem saddle_contour {F : ℂ → ℂ} (hF : Differentiable ℂ F) {φ : ℝ} (hφ : 0 ≤ φ)
    (h1 : IntegrableOn (fun u : ℝ => F (u + ((-φ : ℝ) : ℂ) * I)) (Iic φ))
    (h2 : IntegrableOn (fun u : ℝ => F (u + φ * I)) (Iic (-φ)))
    (hdec : ∀ ε > 0, ∃ R : ℝ, ∀ u ≤ R, ∀ θ ∈ Icc (-φ) φ, ‖F (u + θ * I)‖ ≤ ε) :
    ∫ u in Iic φ, F (u + ((-φ : ℝ) : ℂ) * I) =
      (∫ u in Iic (-φ), F (u + φ * I)) + ∫ t in (-φ)..φ, F ((1 - I) * t) * (1 - I) := by
  obtain ⟨P, hP⟩ := hF.isExactOn_univ
  have hP' : ∀ z, HasDerivAt P (F z) z := fun z => hP z (mem_univ z)
  have hL := left_tail hP' hF.continuous (by linarith : -φ ≤ φ) h1 h2 hdec
  have hS := seg_integral hP' hF.continuous 0 (1 - I) (-φ) φ
  simp only [zero_add] at hS
  rw [hS]
  have e1 : (1 - I) * ((φ : ℝ) : ℂ) = (φ : ℂ) + ((-φ : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : (1 - I) * ((-φ : ℝ) : ℂ) = ((-φ : ℝ) : ℂ) + (φ : ℂ) * I := by push_cast; ring
  rw [e1, e2]
  linear_combination hL

end Selberg.GapTwo
