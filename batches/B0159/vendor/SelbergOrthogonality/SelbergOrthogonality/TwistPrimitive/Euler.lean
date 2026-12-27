module

public import SelbergOrthogonality.TwistPrimitive.Contour
public import SelbergDefinitions.Statement.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

def freq (i : Nat.Primes × ℕ) : ℝ := ((i.2 + 1 : ℕ) : ℝ) * Real.log (i.1 : ℕ)

def coef (b : ℕ → ℕ → ℂ) (i : Nat.Primes × ℕ) : ℂ := b i.1 (i.2 + 1) * (freq i : ℂ)

def primeLog (b : ℕ → ℕ → ℂ) (s : ℂ) : ℂ := ∑' i, -(coef b i * cexp (-(s * freq i)))

lemma freq_nonneg (i : Nat.Primes × ℕ) : 0 ≤ freq i := by
  unfold freq
  have : (1 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by exact_mod_cast i.1.prop.one_lt.le
  positivity

lemma logTerm_eq (b : ℕ → ℕ → ℂ) (w : ℂ) (i : Nat.Primes × ℕ) :
    logTerm b w i = b i.1 (i.2 + 1) * cexp (-(w * freq i)) := by
  unfold logTerm freq
  congr 1
  have hp : ((i.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast i.1.prop.ne_zero
  rw [cpow_def_of_ne_zero hp, ← Complex.exp_nat_mul, ← Complex.natCast_log]
  congr 1
  push_cast
  ring

lemma norm_cexp_freq (w : ℂ) (i : Nat.Primes × ℕ) :
    ‖cexp (-(w * freq i))‖ = Real.exp (-(w.re * freq i)) := by
  rw [Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

lemma norm_logTerm_le {b : ℕ → ℕ → ℂ} {σ : ℝ} {w : ℂ} (hw : σ ≤ w.re) (i : Nat.Primes × ℕ) :
    ‖logTerm b w i‖ ≤ ‖logTerm b σ i‖ := by
  rw [logTerm_eq, logTerm_eq, norm_mul, norm_mul, norm_cexp_freq, norm_cexp_freq, ofReal_re]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have := freq_nonneg i
  nlinarith

lemma mul_exp_le (x : ℝ) : x * Real.exp (-(x / 2)) ≤ 2 := by
  have h1 := Real.add_one_le_exp (x / 2)
  have h2 : 0 < Real.exp (x / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h2]
  linarith

lemma summable_coef {b : ℕ → ℕ → ℂ} (hb : Summable (logTerm b ((3 / 2 : ℝ) : ℂ))) :
    Summable fun i => ‖coef b i‖ * Real.exp (-(2 * freq i)) := by
  have hn : Summable fun i => ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ := summable_norm_iff.mpr hb
  refine (hn.mul_left 2).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  rw [logTerm_eq, norm_mul, norm_cexp_freq, coef, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (freq_nonneg i)]
  have := mul_exp_le (freq i)
  have e : Real.exp (-(2 * freq i)) = Real.exp (-(freq i / 2)) * Real.exp (-((3 / 2 : ℝ) * freq i)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [ofReal_re]
  rw [e]
  calc ‖b (↑i.1) (i.2 + 1)‖ * freq i * (Real.exp (-(freq i / 2)) * Real.exp (-(3 / 2 * freq i)))
      = ‖b (↑i.1) (i.2 + 1)‖ * Real.exp (-(3 / 2 * freq i)) * (freq i * Real.exp (-(freq i / 2))) := by
        ring
    _ ≤ ‖b (↑i.1) (i.2 + 1)‖ * Real.exp (-(3 / 2 * freq i)) * 2 := by gcongr
    _ = 2 * (‖b (↑i.1) (i.2 + 1)‖ * Real.exp (-(3 / 2 * freq i))) := by ring

lemma hasDerivAt_logTerm (b : ℕ → ℕ → ℂ) (i : Nat.Primes × ℕ) (w : ℂ) :
    HasDerivAt (fun w => logTerm b w i) (-(coef b i * cexp (-(w * freq i)))) w := by
  have e : (fun w => logTerm b w i) = fun w => b i.1 (i.2 + 1) * cexp (-(w * freq i)) := by
    funext w; exact logTerm_eq b w i
  rw [e]
  have h1 : HasDerivAt (fun w : ℂ => -(w * freq i)) (-(freq i : ℂ)) w :=
    (hasDerivAt_mul_const (freq i : ℂ)).neg
  have := (h1.cexp).const_mul (b i.1 (i.2 + 1))
  convert this using 1
  unfold coef
  ring

lemma logSeries_hasDeriv {b : ℕ → ℕ → ℂ} (hb : Summable (logTerm b ((3 / 2 : ℝ) : ℂ)))
    {s : ℂ} (hs : 3 / 2 < s.re) :
    DifferentiableAt ℂ (fun w => ∑' i, logTerm b w i) s ∧
      deriv (fun w => ∑' i, logTerm b w i) s = primeLog b s := by
  have hn : Summable fun i => ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ := summable_norm_iff.mpr hb
  set U : Set ℂ := {w | 3 / 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : ∀ i, DifferentiableOn ℂ (fun w => logTerm b w i) U := fun i w _ =>
    (hasDerivAt_logTerm b i w).differentiableAt.differentiableWithinAt
  have hle : ∀ i, ∀ w ∈ U, ‖logTerm b w i‖ ≤ ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ := fun i w hw =>
    norm_logTerm_le (le_of_lt hw) i
  refine ⟨((differentiableOn_tsum_of_summable_norm hn hd hU hle) s hs).differentiableAt
    (hU.mem_nhds hs), ?_⟩
  have := hasSum_deriv_of_summable_norm hn hd hU hle hs
  rw [← this.tsum_eq, primeLog]
  exact tsum_congr fun i => (hasDerivAt_logTerm b i s).deriv

lemma line_integrable_lap {h : ℝ → ℂ} (hb : Bump h) (c : ℝ) :
    Integrable fun t : ℝ => lap h (c + t * I) := by
  obtain ⟨C, hC⟩ := hb.norm_lap_le_inv |c - 1 / 2|
  refine integrable_of_inv_bound (C := C) (hb.differentiable.continuous.comp (by fun_prop))
    fun t => ?_
  have := hC (c + t * I) (by simp)
  simpa using this

theorem prime_lines {h : ℝ → ℂ} (hb : Bump h) {b : ℕ → ℕ → ℂ}
    (hs : Summable fun i => ‖coef b i‖ * Real.exp (-(2 * freq i))) :
    (∫ t : ℝ, lap h (2 + t * I) * primeLog b (2 + t * I)) +
      ∫ t : ℝ, lap h (-1 + t * I) * conj (primeLog b (2 + t * I)) =
      -(2 * Real.pi) * ∑' i, cexp (-(freq i / 2 : ℂ)) *
        (coef b i * h (freq i) + conj (coef b i) * h (-freq i)) := by
  set Φ := lap h
  have hi2 : Integrable fun t : ℝ => Φ (2 + t * I) := by
    simpa using line_integrable_lap hb 2
  have hi1 : Integrable fun t : ℝ => Φ (-1 + t * I) := by
    simpa using line_integrable_lap hb (-1)
  have hn2 : ∀ i (t : ℝ), ‖cexp (-((2 + t * I) * freq i))‖ = Real.exp (-(2 * freq i)) := by
    intro i t; rw [norm_cexp_freq]; simp
  have hcexp : ∀ i (t : ℝ), conj (cexp (-((2 + t * I) * freq i))) =
      cexp (-(freq i : ℂ)) * cexp (-((-1 + t * I) * (-freq i : ℝ))) := by
    intro i t
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, map_add, conj_ofReal, conj_I]
    push_cast
    simp only [map_ofNat]
    ring
  set F2 : Nat.Primes × ℕ → ℝ → ℂ := fun i t =>
    Φ (2 + t * I) * -(coef b i * cexp (-((2 + t * I) * freq i))) with hF2
  set F1 : Nat.Primes × ℕ → ℝ → ℂ := fun i t =>
    Φ (-1 + t * I) * conj (-(coef b i * cexp (-((2 + t * I) * freq i)))) with hF1
  have hF2i : ∀ i, Integrable (F2 i) := by
    intro i
    refine (hi2.norm.mul_const (‖coef b i‖ * Real.exp (-(2 * freq i)))).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · exact (hi2.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    · simp only [hF2, norm_mul, norm_neg, hn2]
      exact le_of_eq (by ring)
  have hF1i : ∀ i, Integrable (F1 i) := by
    intro i
    refine (hi1.norm.mul_const (‖coef b i‖ * Real.exp (-(2 * freq i)))).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · exact (hi1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
        (Complex.continuous_conj.comp (by fun_prop))))
    · simp only [hF1, norm_mul, Complex.norm_conj, norm_neg, hn2]
      exact le_of_eq (by ring)
  have hF2n : ∀ i, ∫ t, ‖F2 i t‖ = (‖coef b i‖ * Real.exp (-(2 * freq i))) * ∫ t : ℝ, ‖Φ (2 + t * I)‖ := by
    intro i
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF2, norm_mul, norm_neg, hn2]; ring
  have hF1n : ∀ i, ∫ t, ‖F1 i t‖ = (‖coef b i‖ * Real.exp (-(2 * freq i))) * ∫ t : ℝ, ‖Φ (-1 + t * I)‖ := by
    intro i
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF1, norm_mul, Complex.norm_conj, norm_neg, hn2]; ring
  have hs2 : Summable fun i => ∫ t, ‖F2 i t‖ := by
    simp only [hF2n]; exact hs.mul_right _
  have hs1 : Summable fun i => ∫ t, ‖F1 i t‖ := by
    simp only [hF1n]; exact hs.mul_right _
  have e2 : ∫ t : ℝ, Φ (2 + t * I) * primeLog b (2 + t * I) = ∑' i, ∫ t, F2 i t := by
    rw [integral_tsum_of_summable_integral_norm hF2i hs2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF2, primeLog]
    rw [tsum_mul_left]
  have e1 : ∫ t : ℝ, Φ (-1 + t * I) * conj (primeLog b (2 + t * I)) = ∑' i, ∫ t, F1 i t := by
    rw [integral_tsum_of_summable_integral_norm hF1i hs1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF1, primeLog]
    rw [Complex.conj_tsum, tsum_mul_left]
  have v2 : ∀ i, ∫ t, F2 i t = -(2 * Real.pi) *
      (cexp (-(freq i / 2 : ℂ)) * (coef b i * h (freq i))) := by
    intro i
    have := hb.line_fourier 2 (freq i)
    simp only [hF2]
    have e : (fun t : ℝ => Φ (2 + t * I) * -(coef b i * cexp (-((2 + t * I) * freq i)))) =
        fun t : ℝ => -coef b i *
          (lap h ((2 : ℝ) + t * I) * cexp (-(((2 : ℝ) + t * I) * freq i))) := by
      funext t; push_cast; ring
    rw [e, integral_const_mul, this]
    have e' : (-(1 / 2 : ℂ) * (freq i : ℂ)) = -(freq i / 2 : ℂ) := by ring
    rw [e']
    ring
  have v1 : ∀ i, ∫ t, F1 i t = -(2 * Real.pi) *
      (cexp (-(freq i / 2 : ℂ)) * (conj (coef b i) * h (-freq i))) := by
    intro i
    have := hb.line_fourier (-1) (-freq i)
    simp only [hF1]
    have e : (fun t : ℝ => Φ (-1 + t * I) * conj (-(coef b i * cexp (-((2 + t * I) * freq i))))) =
        fun t : ℝ => -(conj (coef b i) * cexp (-(freq i : ℂ))) *
          (lap h ((-1 : ℝ) + t * I) * cexp (-(((-1 : ℝ) + t * I) * (-freq i : ℝ)))) := by
      funext t
      rw [map_neg, map_mul, hcexp]
      push_cast; ring
    rw [e, integral_const_mul, this]
    have e3 : cexp (-(freq i : ℂ)) * cexp (-(1 / 2 : ℂ) * ((-freq i : ℝ) : ℂ)) =
        cexp (-(freq i / 2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc -(conj (coef b i) * cexp (-(freq i : ℂ))) *
          (2 * Real.pi * (cexp (-(1 / 2 : ℂ) * ((-freq i : ℝ) : ℂ)) * h (-freq i)))
        = -(2 * Real.pi) * ((cexp (-(freq i : ℂ)) * cexp (-(1 / 2 : ℂ) * ((-freq i : ℝ) : ℂ))) *
            (conj (coef b i) * h (-freq i))) := by ring
      _ = _ := by rw [e3]
  have hsv2 : Summable fun i => ∫ t, F2 i t :=
    hs2.of_norm_bounded fun i => norm_integral_le_integral_norm _
  have hsv1 : Summable fun i => ∫ t, F1 i t :=
    hs1.of_norm_bounded fun i => norm_integral_le_integral_norm _
  rw [e2, e1, ← hsv2.tsum_add hsv1, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [v2, v1]
  ring

lemma primeLog_continuousOn {b : ℕ → ℕ → ℂ} (hb : Summable (logTerm b ((3 / 2 : ℝ) : ℂ))) :
    ContinuousOn (primeLog b) {w | 3 / 2 < w.re} := by
  have hn : Summable fun i => ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ := summable_norm_iff.mpr hb
  set U : Set ℂ := {w | 3 / 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : ∀ i, DifferentiableOn ℂ (fun w => logTerm b w i) U := fun i w _ =>
    (hasDerivAt_logTerm b i w).differentiableAt.differentiableWithinAt
  have hle : ∀ i, ∀ w ∈ U, ‖logTerm b w i‖ ≤ ‖logTerm b ((3 / 2 : ℝ) : ℂ) i‖ := fun i w hw =>
    norm_logTerm_le (le_of_lt hw) i
  have hE := differentiableOn_tsum_of_summable_norm hn hd hU hle
  refine ((hE.deriv hU).continuousOn).congr fun w hw => ?_
  exact ((logSeries_hasDeriv hb hw).2).symm

lemma norm_primeLog_le {b : ℕ → ℕ → ℂ}
    (hs : Summable fun i => ‖coef b i‖ * Real.exp (-(2 * freq i))) {w : ℂ} (hw : 2 ≤ w.re) :
    ‖primeLog b w‖ ≤ ∑' i, ‖coef b i‖ * Real.exp (-(2 * freq i)) := by
  refine tsum_of_norm_bounded hs.hasSum fun i => ?_
  rw [norm_neg, norm_mul, norm_cexp_freq]
  gcongr
  have := freq_nonneg i
  nlinarith

end Selberg.Explicit
