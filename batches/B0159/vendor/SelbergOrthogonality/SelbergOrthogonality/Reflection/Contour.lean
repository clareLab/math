module

public import SelbergOrthogonality.Reflection.Setup
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology

open scoped Interval

namespace Selberg.Reflection

def Decay (g : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀, ∀ x t, a ≤ x → x ≤ b → T₀ ≤ |t| → ‖g (pt x t)‖ ≤ ε

lemma hint_small {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b) :
    ∀ ε > 0, ∃ T₀, ∀ y, T₀ ≤ |y| → ‖HIntegral g a b y‖ ≤ ε := by
  intro ε hε
  have hba : 0 < b - a + 1 := by linarith
  obtain ⟨T₀, hT⟩ := hg (ε / (b - a + 1)) (div_pos hε hba)
  refine ⟨T₀, fun y hy => ?_⟩
  rw [HIntegral]
  have hb : ∀ x ∈ Ι a b, ‖g (↑x + ↑y * I)‖ ≤ ε / (b - a + 1) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact hT x y hx.1.le hx.2 hy
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h2 : ε / (b - a + 1) * |b - a| ≤ ε := by
    rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans h2

lemma hint_tendsto {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b) {u : ℝ → ℝ}
    (hu : ∀ T, 0 ≤ T → |u T| = T) :
    Tendsto (fun T : ℝ => HIntegral g a b (u T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT⟩ := hint_small hab hg (ε / 2) (by positivity)
  refine ⟨max T₀ 0, fun T hT' => ?_⟩
  rw [dist_zero_right]
  have h0 : 0 ≤ T := le_of_max_le_right hT'
  have := hT (u T) (by rw [hu T h0]; exact le_of_max_le_left hT')
  linarith

lemma vint_tendsto {g : ℂ → ℂ} {x : ℝ} (hg : Integrable (fun t => g (pt x t))) :
    Tendsto (fun T : ℝ => VIntegral g x (-T) T) atTop (𝓝 (I • ∫ t, g (pt x t))) := by
  unfold VIntegral
  exact (intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma rect_tendsto {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b)
    (ha : Integrable (fun t => g (pt a t))) (hb : Integrable (fun t => g (pt b t))) :
    Tendsto (fun T : ℝ => RectangleIntegral g (pt a (-T)) (pt b T)) atTop
      (𝓝 (I • (∫ t, g (pt b t)) - I • ∫ t, g (pt a t))) := by
  have e : ∀ T : ℝ, RectangleIntegral g (pt a (-T)) (pt b T) =
      HIntegral g a b (-T) - HIntegral g a b T + VIntegral g b (-T) T - VIntegral g a (-T) T := by
    intro T; simp [RectangleIntegral, pt_re, pt_im]
  simp_rw [e]
  have h1 := hint_tendsto hab hg (u := fun T => -T) (fun T hT => by rw [abs_neg, abs_of_nonneg hT])
  have h2 := hint_tendsto hab hg (u := fun T => T) (fun _ hT => abs_of_nonneg hT)
  have := ((h1.sub h2).add (vint_tendsto hb)).sub (vint_tendsto ha)
  simpa using this

lemma rect_sub_strip {a b T : ℝ} (hab : a ≤ b) :
    Rectangle (pt a (-T)) (pt b T) ⊆ {w : ℂ | a ≤ w.re ∧ w.re ≤ b} := by
  intro w hw
  simp only [Rectangle, mem_reProdIm, pt_re, pt_im, uIcc_of_le hab] at hw
  exact ⟨hw.1.1, hw.1.2⟩

theorem shift_noPole {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ g w) (hg : Decay g a b)
    (ha : Integrable (fun t => g (pt a t))) (hb : Integrable (fun t => g (pt b t))) :
    ∫ t, g (pt b t) = ∫ t, g (pt a t) := by
  have hlim := rect_tendsto hab hg ha hb
  have hzero : ∀ T : ℝ, 0 ≤ T → RectangleIntegral g (pt a (-T)) (pt b T) = 0 := by
    intro T hT
    exact HolomorphicOn.vanishesOnRectangle (U := {w : ℂ | a ≤ w.re ∧ w.re ≤ b})
      (fun w hw => (hd w hw.1 hw.2).differentiableWithinAt) (rect_sub_strip hab)
  have hev : (fun T : ℝ => RectangleIntegral g (pt a (-T)) (pt b T)) =ᶠ[atTop] fun _ => 0 :=
    eventually_atTop.mpr ⟨0, hzero⟩
  have h := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  rw [← smul_sub, smul_eq_zero] at h
  rcases h with h | h
  · exact absurd h I_ne_zero
  · exact sub_eq_zero.mp h

theorem shift_pole {h : ℂ → ℂ} {a b : ℝ} {z : ℂ} (hza : a < z.re) (hzb : z.re < b)
    (hd : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ h w)
    (hg : Decay (fun w => h w / (z - w)) a b)
    (ha : Integrable (fun t => h (pt a t) / (z - pt a t)))
    (hb : Integrable (fun t => h (pt b t) / (z - pt b t))) :
    (∫ t, h (pt b t) / (z - pt b t)) - ∫ t, h (pt a t) / (z - pt a t) =
      -(2 * Real.pi : ℂ) * h z := by
  have hab : a ≤ b := by linarith
  have hlim := rect_tendsto (g := fun w => h w / (z - w)) hab hg ha hb
  have hval : ∀ T : ℝ, |z.im| < T →
      RectangleIntegral (fun w => h w / (z - w)) (pt a (-T)) (pt b T) =
        (2 * Real.pi * I) * (-h z) := by
    intro T hT
    have hT0 : 0 ≤ T := (abs_nonneg _).trans hT.le
    have hnhds : Rectangle (pt a (-T)) (pt b T) ∈ 𝓝 z := by
      rw [rectangle_mem_nhds_iff]
      simp only [pt_re, pt_im, mem_reProdIm, uIoo_of_le hab, uIoo_of_le (by linarith : -T ≤ T)]
      have := abs_lt.mp hT
      exact ⟨⟨hza, hzb⟩, ⟨by linarith, by linarith⟩⟩
    have hdiff : DifferentiableOn ℂ h (Rectangle (pt a (-T)) (pt b T)) := fun w hw =>
      (hd w (rect_sub_strip hab hw).1 (rect_sub_strip hab hw).2).differentiableWithinAt
    have hres := ResidueTheoremOnRectangleWithSimplePole (f := fun w => h w / (z - w))
      (g := -dslope h z) (A := -h z) (by simp [pt_re]; exact hab) (by simp [pt_im]; linarith)
      hnhds ((differentiableOn_dslope hnhds).mpr hdiff).neg (by
        intro w hw
        have hne : w ≠ z := hw.2
        have hne' : w - z ≠ 0 := sub_ne_zero.mpr hne
        have hne'' : z - w ≠ 0 := sub_ne_zero.mpr hne.symm
        simp only [Pi.sub_apply, Pi.neg_apply, dslope_of_ne _ hne, slope_def_field]
        field_simp
        ring)
    rw [RectangleIntegral', smul_eq_mul] at hres
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    rw [← hres]
    field_simp
  have hev : (fun T : ℝ => RectangleIntegral (fun w => h w / (z - w)) (pt a (-T)) (pt b T)) =ᶠ[atTop]
      fun _ => (2 * Real.pi * I) * (-h z) :=
    eventually_atTop.mpr ⟨|z.im| + 1, fun T hT => hval T (by linarith)⟩
  have hu := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  rw [← smul_sub, smul_eq_mul] at hu
  have hI : I ≠ 0 := I_ne_zero
  have : (∫ t, h (pt b t) / (z - pt b t)) - ∫ t, h (pt a t) / (z - pt a t) =
      I⁻¹ * ((2 * Real.pi * I) * (-h z)) := by
    rw [← hu]; field_simp
  rw [this]
  field_simp

end Selberg.Reflection
