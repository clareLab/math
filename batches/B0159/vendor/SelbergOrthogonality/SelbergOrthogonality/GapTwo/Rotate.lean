module

public import PrimeNumberTheoremAnd.PerronFormula
public import SelbergOrthogonality.GapTwo.Defs

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology
open scoped Interval

namespace Selberg.GapTwo

theorem hline_eq {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → DifferentiableAt ℂ F z)
    (hlim : ∀ ε > 0, ∃ R, ∀ z : ℂ, R ≤ |z.re| → a ≤ z.im → z.im ≤ b → ‖F z‖ ≤ ε)
    (ha : Integrable (fun u : ℝ => F (u + a * I)))
    (hb : Integrable (fun u : ℝ => F (u + b * I))) :
    ∫ u : ℝ, F (u + a * I) = ∫ u : ℝ, F (u + b * I) := by
  set f : ℂ → ℂ := fun ξ => F (I * ξ) with hfdef
  have hpt (σ t : ℝ) : f (σ + t * I) = F (((-t : ℝ) : ℂ) + σ * I) := by
    simp only [hfdef]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have key (σ : ℝ) : ∫ t : ℝ, f (σ + t * I) = ∫ u : ℝ, F (u + σ * I) := by
    simp_rw [hpt]
    exact integral_neg_eq_self (fun u : ℝ => F (u + σ * I)) volume
  have hlimit : ∀ l : Filter ℝ, (∀ R : ℝ, ∀ᶠ y in l, R ≤ |y|) →
      Tendsto (fun y : ℝ => ∫ x in a..b, f (x + y * I)) l (𝓝 0) := by
    intro l hl
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < 2 * (b - a + 1) := by linarith
    obtain ⟨R, hR⟩ := hlim (ε / (2 * (b - a + 1))) (by positivity)
    filter_upwards [hl R] with y hy
    rw [dist_zero_right]
    have hb' : ∀ x ∈ Ι a b, ‖f (x + y * I)‖ ≤ ε / (2 * (b - a + 1)) := by
      intro x hx
      rw [uIoc_of_le hab] at hx
      rw [hpt]
      apply hR
      · simpa using hy
      · simpa using hx.1.le
      · simpa using hx.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb').trans_lt ?_
    rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  have hv := verticalIntegral_eq_verticalIntegral (f := f) (σ := a) (σ' := b) ?_
    (hlimit _ fun R => (eventually_le_atBot (-R)).mono fun y hy => by
      linarith [neg_le_abs y])
    (hlimit _ fun R => (eventually_ge_atTop R).mono fun y hy => hy.trans (le_abs_self y)) ?_ ?_
  · unfold VerticalIntegral at hv
    rw [key, key] at hv
    exact smul_right_injective _ I_ne_zero hv
  · intro z hz
    rw [Complex.mem_reProdIm, uIcc_of_le hab] at hz
    have hd : DifferentiableAt ℂ F (I * z) := hF _ (by simpa using hz.1.1) (by simpa using hz.1.2)
    exact (hd.comp z ((differentiableAt_id).const_mul I)).differentiableWithinAt
  · simp_rw [hpt]
    exact ha.comp_neg
  · simp_rw [hpt]
    exact hb.comp_neg

theorem ofReal_exp_cpow (u : ℝ) (w : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ w = cexp (u * w) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]

theorem hline_ray (h : ℂ → ℂ) (θ : ℝ) (w : ℂ) :
    ∫ u : ℝ, h (cexp (u + θ * I)) * cexp (w * (u + θ * I)) =
      cexp (θ * I * w) * ∫ ρ : ℝ in Ioi 0, h (ρ * cexp (θ * I)) * (ρ : ℂ) ^ (w - 1) := by
  rw [← integral_comp_exp, ← integral_const_mul]
  congr 1
  funext u
  rw [Complex.exp_add, real_smul, ← Complex.ofReal_exp, ofReal_exp_cpow,
    show cexp (w * (u + θ * I)) = cexp (θ * I * w) * cexp (u * w) by
      rw [← Complex.exp_add]; ring_nf]
  have : cexp (u * (w - 1)) * (Real.exp u : ℂ) = cexp (u * w) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
  rw [← this]
  ring

theorem integrable_hline_ray {h : ℂ → ℂ} {θ : ℝ} {w : ℂ}
    (hi : IntegrableOn (fun ρ : ℝ => h (ρ * cexp (θ * I)) * (ρ : ℂ) ^ (w - 1)) (Ioi 0)) :
    Integrable (fun u : ℝ => h (cexp (u + θ * I)) * cexp (w * (u + θ * I))) := by
  have := ((integrable_comp_exp _).mpr hi).const_mul (cexp (θ * I * w))
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [real_smul]
  rw [Complex.exp_add, ← Complex.ofReal_exp, ofReal_exp_cpow,
    show cexp (w * (u + θ * I)) = cexp (θ * I * w) * cexp (u * w) by
      rw [← Complex.exp_add]; ring_nf]
  have : cexp (u * (w - 1)) * (Real.exp u : ℂ) = cexp (u * w) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
  rw [← this, Complex.ofReal_exp]
  ring

theorem ray_rotate {h : ℂ → ℂ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (w : ℂ)
    (hd : ∀ ρ θ : ℝ, 0 < ρ → θ₁ ≤ θ → θ ≤ θ₂ → DifferentiableAt ℂ h (ρ * cexp (θ * I)))
    (hlim : ∀ ε > 0, ∃ r R : ℝ, 0 < r ∧ ∀ ρ θ : ℝ, 0 < ρ → θ₁ ≤ θ → θ ≤ θ₂ →
      (ρ ≤ r ∨ R ≤ ρ) → ‖h (ρ * cexp (θ * I))‖ * ρ ^ w.re ≤ ε)
    (h1 : IntegrableOn (fun ρ : ℝ => h (ρ * cexp (θ₁ * I)) * (ρ : ℂ) ^ (w - 1)) (Ioi 0))
    (h2 : IntegrableOn (fun ρ : ℝ => h (ρ * cexp (θ₂ * I)) * (ρ : ℂ) ^ (w - 1)) (Ioi 0)) :
    cexp (θ₁ * I * w) * ∫ ρ : ℝ in Ioi 0, h (ρ * cexp (θ₁ * I)) * (ρ : ℂ) ^ (w - 1) =
      cexp (θ₂ * I * w) * ∫ ρ : ℝ in Ioi 0, h (ρ * cexp (θ₂ * I)) * (ρ : ℂ) ^ (w - 1) := by
  rw [← hline_ray, ← hline_ray]
  set F : ℂ → ℂ := fun ζ => h (cexp ζ) * cexp (w * ζ) with hFdef
  have hexp (ζ : ℂ) : cexp ζ = (Real.exp ζ.re : ℂ) * cexp (ζ.im * I) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have e1 : ∀ θ : ℝ, (fun u : ℝ => h (cexp (u + θ * I)) * cexp (w * (u + θ * I))) =
      fun u : ℝ => F (u + θ * I) := fun θ => rfl
  rw [e1, e1]
  apply hline_eq hθ
  · intro z hz1 hz2
    simp only [hFdef]
    refine DifferentiableAt.mul ?_ (by fun_prop)
    have := hd (Real.exp z.re) z.im (Real.exp_pos _) hz1 hz2
    rw [← hexp] at this
    exact this.comp z (Complex.differentiableAt_exp)
  · intro ε hε
    set M := max |θ₁| |θ₂|
    obtain ⟨r, R, hr, hR⟩ := hlim (ε * Real.exp (-(M * |w.im|))) (by positivity)
    refine ⟨max (-Real.log r) (Real.log (max R 1)), fun z hz hz1 hz2 => ?_⟩
    have hρ : Real.exp z.re ≤ r ∨ R ≤ Real.exp z.re := by
      rcases le_or_gt 0 z.re with h0 | h0
      · right
        rw [abs_of_nonneg h0] at hz
        have := (le_max_right _ _).trans hz
        calc R ≤ max R 1 := le_max_left _ _
          _ = Real.exp (Real.log (max R 1)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp z.re := Real.exp_le_exp.mpr this
      · left
        rw [abs_of_neg h0] at hz
        have := (le_max_left _ _).trans hz
        calc Real.exp z.re ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by linarith)
          _ = r := Real.exp_log hr
    have hb := hR (Real.exp z.re) z.im (Real.exp_pos _) hz1 hz2 hρ
    rw [← hexp] at hb
    simp only [hFdef]
    rw [norm_mul, Complex.norm_exp]
    have hre : (w * z).re ≤ z.re * w.re + M * |w.im| := by
      simp only [Complex.mul_re]
      have : -(w.im * z.im) ≤ |w.im| * |z.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      have hzim : |z.im| ≤ M := by
        rcases le_total 0 z.im with h | h
        · rw [abs_of_nonneg h]; exact (le_abs_self _).trans' hz2 |>.trans (le_max_right _ _)
        · rw [abs_of_nonpos h]; exact (neg_le_neg hz1).trans (neg_le_abs θ₁) |>.trans (le_max_left _ _)
      nlinarith [abs_nonneg w.im, abs_nonneg z.im]
    have hpow : Real.exp z.re ^ w.re = Real.exp (z.re * w.re) := by
      rw [← Real.exp_mul]
    calc ‖h (cexp z)‖ * Real.exp (w * z).re
        ≤ ‖h (cexp z)‖ * Real.exp (z.re * w.re + M * |w.im|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
      _ = (‖h (cexp z)‖ * Real.exp z.re ^ w.re) * Real.exp (M * |w.im|) := by
          rw [hpow, Real.exp_add]; ring
      _ ≤ ε * Real.exp (-(M * |w.im|)) * Real.exp (M * |w.im|) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = ε := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · exact integrable_hline_ray h1
  · exact integrable_hline_ray h2

end Selberg.GapTwo
