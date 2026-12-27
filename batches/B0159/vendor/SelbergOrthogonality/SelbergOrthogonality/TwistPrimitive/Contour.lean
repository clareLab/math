module

public import SelbergOrthogonality.TwistPrimitive.Laplace
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Selberg.Explicit

lemma one_add_sq_le (s : ℂ) : 1 + s.im ^ 2 ≤ (1 + ‖s‖) ^ 2 := by
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [norm_nonneg s]

lemma le_inv_of_decay {x C : ℝ} {s : ℂ} (hx : 0 ≤ x) (h : x * (1 + ‖s‖) ^ 2 ≤ C) :
    x ≤ C * (1 + s.im ^ 2)⁻¹ := by
  have hp : 0 < 1 + s.im ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (one_add_sq_le s) hx).trans h

lemma integrable_of_inv_bound {F : ℝ → ℂ} (hc : Continuous F) {C : ℝ}
    (hb : ∀ t : ℝ, ‖F t‖ ≤ C * (1 + t ^ 2)⁻¹) : Integrable F :=
  (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)

lemma rect_tendsto {f : ℂ → ℂ} {σ₁ σ₂ : ℝ}
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ₁..σ₂, f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ₁..σ₂, f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ => f (σ₁ + y * I))
    (hright : Integrable fun y : ℝ => f (σ₂ + y * I)) :
    Tendsto (fun T : ℝ => RectangleIntegral f (σ₁ - I * T) (σ₂ + I * T)) atTop
      (𝓝 (VerticalIntegral f σ₂ - VerticalIntegral f σ₁)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma horizontal_tendsto {f : ℂ → ℂ} {σ₁ σ₂ C Y₀ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hb : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → Y₀ ≤ |s.im| → ‖f s‖ ≤ C * (1 + |s.im|)⁻¹) :
    Tendsto (fun y : ℝ => ∫ x : ℝ in σ₁..σ₂, f (x + y * I)) atBot (𝓝 0) ∧
    Tendsto (fun y : ℝ => ∫ x : ℝ in σ₁..σ₂, f (x + y * I)) atTop (𝓝 0) := by
  have key : ∀ y : ℝ, Y₀ ≤ |y| →
      ‖∫ x : ℝ in σ₁..σ₂, f (x + y * I)‖ ≤ C * (1 + |y|)⁻¹ * |σ₂ - σ₁| := by
    intro y hy
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hσ] at hx
    have := hb (x + y * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) (by simpa using hy)
    simpa using this
  have habs : Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := by
    have h := tendsto_norm_cocompact_atTop (E := ℝ)
    exact h.congr fun y => Real.norm_eq_abs y
  have hlim : Tendsto (fun y : ℝ => C * (1 + |y|)⁻¹ * |σ₂ - σ₁|) (cocompact ℝ) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => (1 + |y|)⁻¹) (cocompact ℝ) (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact tendsto_atTop_add_const_left _ 1 habs
    simpa using (this.const_mul C).mul_const |σ₂ - σ₁|
  have hev : ∀ᶠ y : ℝ in cocompact ℝ, Y₀ ≤ |y| :=
    habs.eventually (eventually_ge_atTop Y₀)
  have hmain : Tendsto (fun y : ℝ => ∫ x : ℝ in σ₁..σ₂, f (x + y * I)) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun y hy => key y hy) hlim
  exact ⟨hmain.mono_left atBot_le_cocompact, hmain.mono_left atTop_le_cocompact⟩

theorem residue_strip {G : ℂ → ℂ} (hG : Differentiable ℂ G) {σ₁ σ₂ C : ℝ} (hσ : σ₁ < σ₂)
    (hC : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖G s‖ * (1 + ‖s‖) ^ 2 ≤ C)
    {ρ : ℂ} (h1 : σ₁ < ρ.re) (h2 : ρ.re < σ₂) :
    VerticalIntegral (fun s => G s / (s - ρ)) σ₂ - VerticalIntegral (fun s => G s / (s - ρ)) σ₁ =
      2 * Real.pi * I * G ρ := by
  set f : ℂ → ℂ := fun s => G s / (s - ρ) with hf
  have hT : ∀ T : ℝ, |ρ.im| < T →
      RectangleIntegral f (σ₁ - I * T) (σ₂ + I * T) = 2 * Real.pi * I * G ρ := by
    intro T hT
    have hTp : -T < ρ.im ∧ ρ.im < T := abs_lt.mp hT
    have hres := ResidueTheoremOnRectangleWithSimplePole (f := f) (g := dslope G ρ) (A := G ρ)
      (p := ρ) (z := σ₁ - I * T) (w := σ₂ + I * T) (by simp; linarith) (by simp; linarith)
      (by
        rw [rectangle_mem_nhds_iff, mem_reProdIm]
        simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
          sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub, add_im]
        rw [Set.uIoo_of_le hσ.le, Set.uIoo_of_le (by linarith)]
        exact ⟨⟨h1, h2⟩, hTp⟩)
      (((differentiableOn_dslope (s := univ) univ_mem).mpr hG.differentiableOn).mono
        (subset_univ _))
      (fun s hs => by
        have hne : s ≠ ρ := hs.2
        simp only [Pi.sub_apply, hf]
        rw [dslope_of_ne _ hne, slope_def_field, sub_div])
    rw [RectangleIntegral'] at hres
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    rw [smul_eq_mul, one_div, inv_mul_eq_iff_eq_mul₀ hpi] at hres
    exact hres
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC σ₁ (by simp) (by simp; linarith))
  have hline : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → σ ≠ ρ.re → Integrable fun y : ℝ => f (σ + y * I) := by
    intro σ hσ1 hσ2 hne
    have hδ : 0 < |σ - ρ.re| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine integrable_of_inv_bound (C := C / |σ - ρ.re|) ?_ fun t => ?_
    · refine Continuous.div (hG.continuous.comp (by fun_prop)) (by fun_prop) fun t h => ?_
      have := congrArg Complex.re h
      simp at this
      exact hne (by linarith)
    · simp only [hf, norm_div]
      have hd : |σ - ρ.re| ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
        calc |σ - ρ.re| = |((σ : ℂ) + t * I - ρ).re| := by simp
          _ ≤ _ := Complex.abs_re_le_norm _
      have hg := le_inv_of_decay (norm_nonneg _) (hC (σ + t * I) (by simp; linarith) (by simp; linarith))
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at hg
      rw [div_le_iff₀ (lt_of_lt_of_le hδ hd)]
      calc ‖G (σ + t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := hg
        _ = C / |σ - ρ.re| * (1 + t ^ 2)⁻¹ * |σ - ρ.re| := by field_simp
        _ ≤ C / |σ - ρ.re| * (1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + t * I - ρ‖ := by gcongr
  obtain ⟨hbot, htop⟩ := horizontal_tendsto (f := f) (C := C) (Y₀ := |ρ.im| + 1) hσ.le
    (fun s hs1 hs2 hy => by
      simp only [hf, norm_div]
      have hd : 1 ≤ ‖s - ρ‖ := by
        have : |s.im| - |ρ.im| ≤ |(s - ρ).im| := by
          simp only [sub_im]; exact abs_sub_abs_le_abs_sub _ _
        linarith [Complex.abs_im_le_norm (s - ρ)]
      have hg := hC s hs1 hs2
      have hp : 0 < 1 + |s.im| := by positivity
      rw [div_le_iff₀ (by linarith), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hp]
      have h3 : 1 + |s.im| ≤ (1 + ‖s‖) ^ 2 := by
        have := Complex.abs_im_le_norm s
        nlinarith [norm_nonneg s]
      calc ‖G s‖ * (1 + |s.im|) ≤ ‖G s‖ * (1 + ‖s‖) ^ 2 := by gcongr
        _ ≤ C := hg
        _ ≤ C * ‖s - ρ‖ := le_mul_of_one_le_right hC0 hd)
  have hlim := rect_tendsto hbot htop (hline σ₁ le_rfl hσ.le (by linarith))
    (hline σ₂ hσ.le le_rfl (by linarith))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop |ρ.im|] with T hT'
  exact (hT T hT').symm

lemma bound_inv_abs {x C : ℝ} {s : ℂ} (hx : 0 ≤ x) (h : x * (1 + ‖s‖) ^ 2 ≤ C) :
    x ≤ C * (1 + |s.im|)⁻¹ := by
  have hp : 0 < 1 + |s.im| := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  have h3 : 1 + |s.im| ≤ (1 + ‖s‖) ^ 2 := by
    have := Complex.abs_im_le_norm s
    nlinarith [norm_nonneg s]
  exact (mul_le_mul_of_nonneg_left h3 hx).trans h

lemma line_integrable {F : ℂ → ℂ} {σ C : ℝ} (hc : Continuous fun t : ℝ => F (σ + t * I))
    (hb : ∀ t : ℝ, ‖F (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2 ≤ C) :
    Integrable fun t : ℝ => F (σ + t * I) := by
  refine integrable_of_inv_bound hc (C := C) fun t => ?_
  have := le_inv_of_decay (norm_nonneg _) (hb t)
  simpa using this

theorem shift_strip {G : ℂ → ℂ} {σ₁ σ₂ C : ℝ} (hσ : σ₁ ≤ σ₂)
    (hG : DifferentiableOn ℂ G (Icc σ₁ σ₂ ×ℂ univ))
    (hC : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖G s‖ * (1 + ‖s‖) ^ 2 ≤ C) :
    VerticalIntegral G σ₂ = VerticalIntegral G σ₁ := by
  have hline : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → Integrable fun y : ℝ => G (σ + y * I) := by
    intro σ h1 h2
    refine line_integrable ?_ fun t => hC _ (by simp; linarith) (by simp; linarith)
    refine hG.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    rw [mem_reProdIm]
    exact ⟨by simp; exact ⟨h1, h2⟩, trivial⟩
  obtain ⟨hbot, htop⟩ := horizontal_tendsto (f := G) (C := C) (Y₀ := 0) hσ
    (fun s h1 h2 _ => bound_inv_abs (norm_nonneg _) (hC s h1 h2))
  have hlim := rect_tendsto hbot htop (hline σ₁ le_rfl hσ) (hline σ₂ hσ le_rfl)
  have hzero : ∀ T : ℝ, RectangleIntegral G (σ₁ - I * T) (σ₂ + I * T) = 0 := by
    intro T
    refine integral_boundary_rect_eq_zero_of_differentiableOn G _ _ (hG.mono ?_)
    intro z hz
    have e1 : ((σ₁ : ℂ) - I * T).re = σ₁ := by simp
    have e2 : ((σ₂ : ℂ) + I * T).re = σ₂ := by simp
    rw [mem_reProdIm, e1, e2, Set.uIcc_of_le hσ] at hz
    exact ⟨hz.1, trivial⟩
  have := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun T => (hzero T).symm))
  exact sub_eq_zero.mp this

end Selberg.Explicit
