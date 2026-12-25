module

public import SelbergOrthogonality.Recovery.MainTermMellinInv
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Selberg

def lgauss (a l x : ℝ) : ℝ := Real.exp (-(l * (Real.log x - a) ^ 2))

def lgaussMellin (a l : ℝ) (s : ℂ) : ℂ :=
  ((π : ℂ) / l) ^ (1 / 2 : ℂ) * Complex.exp (a * s + s ^ 2 / (4 * l))

theorem lgauss_comp_exp (a l u : ℝ) (s : ℂ) :
    Real.exp u • ((Real.exp u : ℂ) ^ (s - 1) • (lgauss a l (Real.exp u) : ℂ)) =
      Complex.exp (-(l : ℂ) * (u : ℂ) ^ 2 + (s + 2 * l * a) * u + (-(l * a ^ 2) : ℂ)) := by
  rw [Complex.real_smul, smul_eq_mul, cpow_ofReal_pos (Real.exp_pos u), Real.log_exp, lgauss,
    Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem lgauss_mellinConvergent (a : ℝ) {l : ℝ} (hl : 0 < l) (s : ℂ) :
    MellinConvergent (fun x => (lgauss a l x : ℂ)) s := by
  unfold MellinConvergent
  rw [← integrable_comp_exp]
  simp_rw [lgauss_comp_exp]
  exact integrable_cexp_quadratic (b := (l : ℂ)) (by simpa using hl) _ _

theorem lgauss_mellin (a : ℝ) {l : ℝ} (hl : 0 < l) (s : ℂ) :
    mellin (fun x => (lgauss a l x : ℂ)) s = lgaussMellin a l s := by
  unfold mellin
  rw [← integral_comp_exp]
  simp_rw [lgauss_comp_exp]
  have hl' : (-(l : ℂ)).re < 0 := by simpa using hl
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [integral_cexp_quadratic hl', neg_neg, lgaussMellin]
  congr 2
  field_simp
  ring

theorem lgaussMellin_norm (a : ℝ) {l : ℝ} (hl : 0 < l) (σ t : ℝ) :
    ‖lgaussMellin a l (line σ t)‖ =
      ‖((π : ℂ) / l) ^ (1 / 2 : ℂ)‖ * Real.exp (a * σ + σ ^ 2 / (4 * l)) *
        Real.exp (-(t ^ 2 / (4 * l))) := by
  rw [lgaussMellin, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  congr 2
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have : (a : ℂ) * line σ t + line σ t ^ 2 / (4 * l) =
      ((a * σ + (σ ^ 2 - t ^ 2) / (4 * l) : ℝ) : ℂ) +
        ((a * t + 2 * σ * t / (4 * l) : ℝ) : ℂ) * Complex.I := by
    unfold line
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [this]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, mul_one]
  ring

theorem lgaussMellin_differentiable (a l : ℝ) : Differentiable ℂ (lgaussMellin a l) := by
  unfold lgaussMellin
  fun_prop

theorem gauss_le_exp_abs {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Real.exp (-(c * t ^ 2)) ≤ Real.exp (1 / (4 * c)) * Real.exp (-|t|) := by
  rw [← Real.exp_add]
  gcongr
  have h1 : 0 ≤ c * (|t| - 1 / (2 * c)) ^ 2 := by positivity
  have h2 : c * (|t| - 1 / (2 * c)) ^ 2 = c * t ^ 2 - |t| + 1 / (4 * c) := by
    rw [sub_sq, mul_add, mul_sub, sq_abs]
    field_simp
    ring
  linarith

theorem lgaussMellin_line_bound (a : ℝ) {l : ℝ} (hl : 0 < l) {A B : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc A B, ∀ t : ℝ,
      ‖lgaussMellin a l (line σ t)‖ ≤ C * Real.exp (-(t ^ 2 / (4 * l))) := by
  set M := max (|a| * |A| + A ^ 2 / (4 * l)) (|a| * |B| + B ^ 2 / (4 * l))
  refine ⟨‖((π : ℂ) / l) ^ (1 / 2 : ℂ)‖ * Real.exp M + 1, by positivity, fun σ hσ t => ?_⟩
  rw [lgaussMellin_norm a hl]
  have hσM : a * σ + σ ^ 2 / (4 * l) ≤ M := by
    have h1 : a * σ ≤ |a| * |σ| := by
      rw [← abs_mul]; exact le_abs_self _
    rcases le_total 0 σ with h0 | h0
    · have : |σ| ≤ |B| := by rw [abs_of_nonneg h0]; exact hσ.2.trans (le_abs_self B)
      have h3 : σ ^ 2 ≤ B ^ 2 := by nlinarith [hσ.2, abs_nonneg B, sq_abs B]
      refine le_trans ?_ (le_max_right _ _)
      have : |a| * |σ| ≤ |a| * |B| := by gcongr
      have : σ ^ 2 / (4 * l) ≤ B ^ 2 / (4 * l) := by gcongr
      linarith
    · have : |σ| ≤ |A| := by
        rw [abs_of_nonpos h0]; exact (neg_le_neg hσ.1).trans (neg_le_abs A)
      have h3 : σ ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs σ, ← sq_abs A]; gcongr
      refine le_trans ?_ (le_max_left _ _)
      have : |a| * |σ| ≤ |a| * |A| := by gcongr
      have : σ ^ 2 / (4 * l) ≤ A ^ 2 / (4 * l) := by gcongr
      linarith
  have := Real.exp_le_exp.mpr hσM
  have hp : 0 ≤ Real.exp (-(t ^ 2 / (4 * l))) := (Real.exp_pos _).le
  calc ‖((π : ℂ) / l) ^ (1 / 2 : ℂ)‖ * Real.exp (a * σ + σ ^ 2 / (4 * l)) *
        Real.exp (-(t ^ 2 / (4 * l)))
      ≤ ‖((π : ℂ) / l) ^ (1 / 2 : ℂ)‖ * Real.exp M * Real.exp (-(t ^ 2 / (4 * l))) := by gcongr
    _ ≤ _ := by gcongr; linarith

theorem integrable_exp_quad (v q : ℝ) :
    Integrable fun w : ℝ => Real.exp (-(w - v) ^ 2 + q * w) := by
  have h := (integrable_cexp_quadratic (b := (1 : ℂ)) (by simp) ((2 * v + q : ℝ) : ℂ)
    ((-(v ^ 2) : ℝ) : ℂ)).norm
  refine h.congr (ae_of_all _ fun w => ?_)
  simp only [Complex.norm_exp]
  congr 1
  rw [show (-1 : ℂ) * (w : ℂ) ^ 2 + ((2 * v + q : ℝ) : ℂ) * w + ((-(v ^ 2) : ℝ) : ℂ) =
    ((-1 * w ^ 2 + (2 * v + q) * w - v ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

theorem eq_zero_of_lgauss {D : ℝ → ℂ} (hDc : ContinuousOn D (Ioi 0)) {C p : ℝ}
    (hDb : ∀ x : ℝ, 0 < x → ‖D x‖ ≤ C * (x ^ p + x ^ (-p)))
    (h0 : ∀ a l : ℝ, 0 < l → ∫ x in Ioi 0, D x * (lgauss a l x : ℂ) = 0) {x : ℝ} (hx : 0 < x) :
    D x = 0 := by
  set v := Real.log x with hv
  set g : ℝ → ℂ := fun w => D (Real.exp w) * ((Real.exp w * Real.exp (-(w - v) ^ 2) : ℝ) : ℂ)
    with hg
  have hDe : Continuous fun w => D (Real.exp w) :=
    hDc.comp_continuous Real.continuous_exp fun w => Real.exp_pos w
  have hgc : Continuous g := hDe.mul (by fun_prop)
  have hgi : Integrable g := by
    refine Integrable.mono' (((integrable_exp_quad v (p + 1)).add
      (integrable_exp_quad v (1 - p))).const_mul C) hgc.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    have hb := hDb (Real.exp w) (Real.exp_pos w)
    rw [hg]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have e1 : Real.exp w ^ p = Real.exp (p * w) := by rw [← Real.exp_mul]; ring_nf
    have e2 : Real.exp w ^ (-p) = Real.exp (-p * w) := by rw [← Real.exp_mul]; ring_nf
    rw [e1, e2] at hb
    have hpos : 0 ≤ Real.exp w * Real.exp (-(w - v) ^ 2) := by positivity
    calc ‖D (Real.exp w)‖ * (Real.exp w * Real.exp (-(w - v) ^ 2))
        ≤ C * (Real.exp (p * w) + Real.exp (-p * w)) *
          (Real.exp w * Real.exp (-(w - v) ^ 2)) := by gcongr
      _ = C * (Real.exp (-(w - v) ^ 2 + (p + 1) * w) + Real.exp (-(w - v) ^ 2 + (1 - p) * w)) := by
        rw [show Real.exp (-(w - v) ^ 2 + (p + 1) * w) =
            Real.exp (p * w) * (Real.exp w * Real.exp (-(w - v) ^ 2)) by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf,
          show Real.exp (-(w - v) ^ 2 + (1 - p) * w) =
            Real.exp (-p * w) * (Real.exp w * Real.exp (-(w - v) ^ 2)) by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
        ring
  have key := Real.tendsto_integral_gaussian_smul' hgi (v := v) hgc.continuousAt
  have hz : ∀ c : ℝ, 0 < c → ∫ w : ℝ, ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
      Complex.exp (-π ^ 2 * c * ‖v - w‖ ^ 2)) • g w = 0 := by
    intro c hc
    have hl : 0 < π ^ 2 * c + 1 := by positivity
    have h1 := h0 v (π ^ 2 * c + 1) hl
    rw [← integral_comp_exp] at h1
    have hpt : ∀ w : ℝ, ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-π ^ 2 * c * ‖v - w‖ ^ 2)) • g w =
        ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ)) *
          (Real.exp w • (D (Real.exp w) * (lgauss v (π ^ 2 * c + 1) (Real.exp w) : ℂ))) := by
      intro w
      have hn : ((‖v - w‖ : ℝ) : ℂ) ^ 2 = ((v : ℂ) - w) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
      rw [hn, hg, lgauss, Real.log_exp, smul_eq_mul, Complex.real_smul]
      simp only
      push_cast
      have : Complex.exp (-(π : ℂ) ^ 2 * c * ((v : ℂ) - w) ^ 2) *
          Complex.exp (-((w : ℂ) - v) ^ 2) =
          Complex.exp (-(((π : ℂ) ^ 2 * c + 1) * ((w : ℂ) - v) ^ 2)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination ((π : ℂ) * c) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) * D (Real.exp w) *
        Complex.exp (w : ℂ) * this
    simp_rw [hpt]
    rw [integral_const_mul, h1, mul_zero]
  have hlim : Tendsto (fun c : ℝ => ∫ w : ℝ, ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
      Complex.exp (-π ^ 2 * c * ‖v - w‖ ^ 2)) • g w) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun c hc => (hz c hc).symm)
  have hgv : g v = 0 := tendsto_nhds_unique key hlim
  rw [hg] at hgv
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, mul_one, hv, Real.exp_log hx] at hgv
  rcases mul_eq_zero.mp hgv with h | h
  · exact h
  · exact absurd h (by exact_mod_cast hx.ne')

end Selberg
