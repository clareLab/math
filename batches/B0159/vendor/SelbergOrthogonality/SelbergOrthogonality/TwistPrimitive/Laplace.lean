module

public import SelbergDefinitions.TwistPrimitive.Laplace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology ContDiff FourierTransform

namespace Selberg.Explicit

def lap (h : ℝ → ℂ) (s : ℂ) : ℂ := ∫ ξ : ℝ, h ξ * cexp ((s - 1 / 2) * ξ)

namespace Bump

variable {h : ℝ → ℂ} (hb : Bump h)
include hb

lemma diff : Bump (_root_.deriv h) :=
  ⟨(contDiff_infty_iff_deriv.mp hb.smooth).2, hb.supp.deriv⟩

lemma iterate (N : ℕ) : Bump (_root_.deriv^[N] h) := by
  induction N with
  | zero => simpa using hb
  | succ N ih => rw [Function.iterate_succ_apply']; exact ih.diff

lemma continuous : Continuous h := hb.smooth.continuous

lemma integrable_mul (s : ℂ) : Integrable (fun ξ : ℝ => h ξ * cexp ((s - 1 / 2) * ξ)) :=
  (hb.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hb.supp.mul_right)

lemma exists_support : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ : ℝ, R < |ξ| → h ξ = 0 := by
  obtain ⟨R, hR⟩ := hb.supp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun ξ hξ => ?_⟩
  by_contra hne
  have hm : ξ ∈ tsupport h := subset_tsupport _ hne
  have := hR hm
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left R 0]

lemma norm_lap_le {R : ℝ} (hR : ∀ ξ : ℝ, R < |ξ| → h ξ = 0) (s : ℂ) :
    ‖lap h s‖ ≤ Real.exp (|s.re - 1 / 2| * R) * ∫ ξ, ‖h ξ‖ := by
  rw [lap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hb.continuous.norm).integrable_of_hasCompactSupport
    hb.supp.norm |>.const_mul _) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm]
  by_cases hξ : R < |ξ|
  · simp [hR ξ hξ]
  push Not at hξ
  gcongr
  have : ((s - 1 / 2) * (ξ : ℂ)).re = (s.re - 1 / 2) * ξ := by simp
  rw [this]
  calc (s.re - 1 / 2) * ξ ≤ |(s.re - 1 / 2) * ξ| := le_abs_self _
    _ = |s.re - 1 / 2| * |ξ| := abs_mul _ _
    _ ≤ |s.re - 1 / 2| * R := by gcongr

lemma lap_deriv (s : ℂ) : (s - 1 / 2) * lap h s = -lap (_root_.deriv h) s := by
  have hd : ∀ ξ : ℝ, HasDerivAt h (_root_.deriv h ξ) ξ := fun ξ =>
    ((hb.smooth.differentiable (by simp)) ξ).hasDerivAt
  have he : ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ => cexp ((s - 1 / 2) * ξ))
      ((s - 1 / 2) * cexp ((s - 1 / 2) * ξ)) ξ := by
    intro ξ
    have := ((hasDerivAt_id (ξ : ℂ)).const_mul (s - 1 / 2)).cexp.comp_ofReal
    simpa [mul_comm] using this
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h)
    (v := fun ξ : ℝ => cexp ((s - 1 / 2) * ξ)) (u' := _root_.deriv h)
    (v' := fun ξ : ℝ => (s - 1 / 2) * cexp ((s - 1 / 2) * ξ))
    (fun ξ _ => hd ξ) (fun ξ _ => he ξ) ?_ ((hb.diff).integrable_mul s) (hb.integrable_mul s)
  · rw [lap, lap, ← integral_const_mul, ← key]
    congr 1; funext ξ; ring
  · have := (hb.integrable_mul s).const_mul (s - 1 / 2)
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.mul_apply]; ring

lemma lap_iterate (N : ℕ) (s : ℂ) :
    (s - 1 / 2) ^ N * lap h s = (-1) ^ N * lap (_root_.deriv^[N] h) s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm ((s - 1 / 2) ^ N), mul_assoc, ih,
      mul_left_comm, (hb.iterate N).lap_deriv s, pow_succ]
    ring

lemma decay (N : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ s : ℂ, |s.re - 1 / 2| ≤ B →
    ‖s - 1 / 2‖ ^ N * ‖lap h s‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := (hb.iterate N).exists_support
  refine ⟨Real.exp (B * R) * ∫ ξ, ‖_root_.deriv^[N] h ξ‖, fun s hs => ?_⟩
  rw [← norm_pow, ← norm_mul, hb.lap_iterate N s, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  refine ((hb.iterate N).norm_lap_le hR s).trans ?_
  gcongr

lemma hasDerivAt_lap (s₀ : ℂ) : HasDerivAt (lap h) (lap (fun ξ => (ξ : ℂ) * h ξ) s₀) s₀ := by
  obtain ⟨R, hR0, hR⟩ := hb.exists_support
  have hbd : Integrable (fun ξ : ℝ => ‖h ξ‖ * (R * Real.exp ((|s₀.re - 1 / 2| + 1) * R))) :=
    ((hb.continuous.norm).integrable_of_hasCompactSupport hb.supp.norm).mul_const _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (x₀ := s₀) (s := Metric.ball s₀ 1)
    (F := fun s (ξ : ℝ) => h ξ * cexp ((s - 1 / 2) * ξ))
    (F' := fun s (ξ : ℝ) => h ξ * ((ξ : ℂ) * cexp ((s - 1 / 2) * ξ)))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => (hb.integrable_mul s).aestronglyMeasurable)
    (hb.integrable_mul s₀)
    ((hb.continuous.mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun ξ s hs => ?_) hbd
    (ae_of_all _ fun ξ s _ => ?_)
  · have e : lap (fun ξ => (ξ : ℂ) * h ξ) s₀ =
        ∫ ξ : ℝ, h ξ * ((ξ : ℂ) * cexp ((s₀ - 1 / 2) * ξ)) := by
      rw [lap]; congr 1; funext ξ; ring
    rw [e]
    exact key.2
  · rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : R < |ξ|
    · simp [hR ξ hξ]
    push Not at hξ
    have hre : |s.re - s₀.re| < 1 := by
      have := Metric.mem_ball.mp hs
      rw [Complex.dist_eq] at this
      calc |s.re - s₀.re| = |(s - s₀).re| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ < 1 := this
    have h3 : ((s - 1 / 2) * (ξ : ℂ)).re ≤ (|s₀.re - 1 / 2| + 1) * R := by
      have : ((s - 1 / 2) * (ξ : ℂ)).re = (s.re - 1 / 2) * ξ := by simp
      rw [this]
      have h4 : |s.re - 1 / 2| ≤ |s₀.re - 1 / 2| + 1 := by
        calc |s.re - 1 / 2| = |(s.re - s₀.re) + (s₀.re - 1 / 2)| := by ring_nf
          _ ≤ |s.re - s₀.re| + |s₀.re - 1 / 2| := abs_add_le _ _
          _ ≤ |s₀.re - 1 / 2| + 1 := by linarith
      calc (s.re - 1 / 2) * ξ ≤ |(s.re - 1 / 2) * ξ| := le_abs_self _
        _ = |s.re - 1 / 2| * |ξ| := abs_mul _ _
        _ ≤ (|s₀.re - 1 / 2| + 1) * R := by gcongr
    gcongr
  · have := (((hasDerivAt_id' s).sub_const (1 / 2 : ℂ)).mul_const (ξ : ℂ)).cexp.const_mul (h ξ)
    convert this using 1
    ring

lemma differentiable : Differentiable ℂ (lap h) := fun s => (hb.hasDerivAt_lap s).differentiableAt

omit hb in
lemma lap_eq_fourier (c w : ℝ) :
    lap h (c - 2 * Real.pi * w * I) = 𝓕 (fun ξ : ℝ => h ξ * cexp ((c - 1 / 2) * ξ)) w := by
  rw [Real.fourier_real_eq_integral_exp_smul, lap]
  congr 1
  funext ξ
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma norm_lap_le_inv (B : ℝ) : ∃ C : ℝ, ∀ s : ℂ, |s.re - 1 / 2| ≤ B →
    ‖lap h s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C₀, h₀⟩ := hb.decay 0 B
  obtain ⟨C₂, h₂⟩ := hb.decay 2 B
  refine ⟨C₀ + C₂, fun s hs => ?_⟩
  have hpos : 0 < 1 + s.im ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have him : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
    have : |s.im| ≤ ‖s - 1 / 2‖ := by
      calc |s.im| = |(s - 1 / 2).im| := by simp
        _ ≤ ‖s - 1 / 2‖ := Complex.abs_im_le_norm _
    nlinarith [abs_nonneg s.im, sq_abs s.im]
  have a := h₀ s hs
  have b := h₂ s hs
  simp only [pow_zero, one_mul] at a
  nlinarith [norm_nonneg (lap h s)]

lemma integrable_fourier (c : ℝ) :
    Integrable (𝓕 (fun ξ : ℝ => h ξ * cexp ((c - 1 / 2) * ξ))) := by
  obtain ⟨C, hC⟩ := hb.norm_lap_le_inv |c - 1 / 2|
  have hg : Integrable (fun w : ℝ => C * (1 + (-(2 * Real.pi) * w) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (neg_ne_zero.mpr (by positivity))).const_mul C
  refine hg.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hb.integrable_mul c)).aestronglyMeasurable
  · rw [← lap_eq_fourier]
    refine (hC _ (by simp)).trans (le_of_eq ?_)
    congr 2
    simp

lemma line_fourier (c L : ℝ) :
    ∫ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I) * L)) =
      2 * Real.pi * (cexp (-(1 / 2 : ℂ) * L) * h L) := by
  set k : ℝ → ℂ := fun ξ => h ξ * cexp ((c - 1 / 2) * ξ) with hk
  have hkc : Continuous k := hb.continuous.mul (by fun_prop)
  have hinv := hkc.fourierInv_fourier_eq (hb.integrable_mul c) (hb.integrable_fourier c)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  set g : ℝ → ℂ := fun y => 𝓕 k y * (cexp (-(c * L : ℂ)) * cexp (2 * Real.pi * y * L * I)) with hg
  have hcomp : ∀ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I) * L)) =
      g ((-(2 * Real.pi)⁻¹) * t) := by
    intro t
    have e1 : (c : ℂ) + t * I = c - 2 * Real.pi * ((-(2 * Real.pi)⁻¹ * t : ℝ) : ℂ) * I := by
      push_cast
      field_simp
      ring
    rw [e1, lap_eq_fourier, ← e1]
    simp only [hg]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [hcomp]
  rw [Measure.integral_comp_mul_left g, hg]
  have hfi : ∫ y : ℝ, 𝓕 k y * (cexp (-(c * L : ℂ)) * cexp (2 * Real.pi * y * L * I)) =
      cexp (-(c * L : ℂ)) * 𝓕⁻ (𝓕 k) L := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    congr 1
    funext y
    rw [smul_eq_mul]
    simp only [Real.inner_apply]
    push_cast
    ring_nf
  rw [hfi, hinv, hk]
  simp only [inv_neg, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    inv_inv, Complex.real_smul]
  rw [show cexp (-(1 / 2 : ℂ) * L) = cexp (-(c * L : ℂ)) * cexp ((c - 1 / 2) * L) by
    rw [← Complex.exp_add]; ring_nf]
  push_cast
  ring

end Bump

end Selberg.Explicit
