module

public import SelbergOrthogonality.TwistPrimitive.ExplicitZeros
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology ContDiff FourierTransform Convolution

namespace Selberg.Explicit

def base (ξ : ℝ) : ℂ := (expNegInvGlue (1 - ξ ^ 2) : ℂ)

lemma base_zero_of {ξ : ℝ} (h : 1 < |ξ|) : base ξ = 0 := by
  simp only [base, Complex.ofReal_eq_zero]
  apply expNegInvGlue.zero_of_nonpos
  have : 1 < ξ ^ 2 := by
    have := sq_lt_sq' (by linarith [neg_abs_le ξ, abs_nonneg ξ]) h
    simpa [sq_abs] using this
  linarith

lemma base_bump : Bump base := by
  refine ⟨?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (by fun_prop))
  · refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun ξ hξ => ?_
    apply base_zero_of
    rw [mem_Icc, not_and_or, not_le, not_le] at hξ
    rcases hξ with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h

lemma base_conj (ξ : ℝ) : conj (base ξ) = base ξ := by simp [base]

lemma base_neg (ξ : ℝ) : base (-ξ) = base ξ := by simp [base]

lemma lap_base_conj (u : ℝ) :
    conj (lap base ((1 / 2 : ℝ) + u * I)) = lap base ((1 / 2 : ℝ) + u * I) := by
  rw [lap, ← integral_conj]
  have e : ∀ ξ : ℝ, conj (base ξ * cexp ((((1 / 2 : ℝ) : ℂ) + u * I - 1 / 2) * ξ)) =
      (fun x : ℝ => base x * cexp ((((1 / 2 : ℝ) : ℂ) + u * I - 1 / 2) * x)) (-ξ) := by
    intro ξ
    simp only
    rw [map_mul, base_conj, base_neg, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
      Complex.conj_I]
    push_cast
    ring
  simp_rw [e]
  exact integral_neg_eq_self (fun x : ℝ => base x * cexp ((((1 / 2 : ℝ) : ℂ) + u * I - 1 / 2) * x)) volume

def rline (u : ℝ) : ℝ := (lap base ((1 / 2 : ℝ) + u * I)).re

lemma lap_base_line (u : ℝ) : lap base ((1 / 2 : ℝ) + u * I) = (rline u : ℂ) :=
  (Complex.conj_eq_iff_re.mp (lap_base_conj u)).symm

def auto : ℝ → ℂ := base ⋆[ContinuousLinearMap.mul ℝ ℂ] base

lemma auto_bump : Bump auto :=
  ⟨HasCompactSupport.contDiff_convolution_left _ base_bump.supp base_bump.smooth
      base_bump.continuous.locallyIntegrable,
    base_bump.supp.convolution _ base_bump.supp⟩

lemma lap_line_fourier (h : ℝ → ℂ) (u : ℝ) :
    lap h ((1 / 2 : ℝ) + u * I) = 𝓕 h (-u / (2 * Real.pi)) := by
  have e1 : (((1 / 2 : ℝ) : ℂ) + u * I) =
      ((1 / 2 : ℝ) : ℂ) - 2 * Real.pi * ((-u / (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring
  have e2 : (fun ξ : ℝ => h ξ * cexp ((((1 / 2 : ℝ) : ℂ) - 1 / 2) * ξ)) = h := by
    funext ξ
    have : (((1 / 2 : ℝ) : ℂ) - 1 / 2) = 0 := by push_cast; ring
    rw [this, zero_mul, Complex.exp_zero, mul_one]
  rw [e1, Bump.lap_eq_fourier, e2]

lemma auto_eq : auto = base ⋆[ContinuousLinearMap.mul ℂ ℂ] base := by
  funext x
  simp only [auto, convolution, ContinuousLinearMap.mul_apply']

lemma lap_auto_line (u : ℝ) : lap auto ((1 / 2 : ℝ) + u * I) = ((rline u ^ 2 : ℝ) : ℂ) := by
  have hi := (base_bump.continuous.integrable_of_hasCompactSupport (μ := volume) base_bump.supp)
  rw [lap_line_fourier auto, auto_eq, Real.fourier_mul_convolution_eq hi hi,
    ← lap_line_fourier base, lap_base_line]
  push_cast
  ring

lemma rline_zero : 0 < rline 0 := by
  have e : lap base ((1 / 2 : ℝ) + (0 : ℝ) * I) = ∫ ξ : ℝ, ((expNegInvGlue (1 - ξ ^ 2) : ℝ) : ℂ) := by
    rw [lap]
    congr 1
    funext ξ
    have : (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 1 / 2) = 0 := by push_cast; ring
    rw [this, zero_mul, Complex.exp_zero, mul_one]
    rfl
  rw [rline, e, integral_complex_ofReal, Complex.ofReal_re]
  have hc : Continuous fun ξ : ℝ => expNegInvGlue (1 - ξ ^ 2) :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hs : HasCompactSupport fun ξ : ℝ => expNegInvGlue (1 - ξ ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun ξ hξ => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hξ
    have h1 : 1 < |ξ| := by
      rcases hξ with h | h
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h)
    have := base_zero_of h1
    simpa [base] using this
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hs
    (fun ξ => expNegInvGlue.nonneg _) (x := 0)
    (by simp)

lemma rline_continuous : Continuous rline :=
  Complex.continuous_re.comp (base_bump.differentiable.continuous.comp (by fun_prop))

def qline (u : ℝ) : ℝ := rline u ^ 2

lemma qline_nonneg (u : ℝ) : 0 ≤ qline u := sq_nonneg _

lemma qline_continuous : Continuous qline := rline_continuous.pow 2

lemma qline_decay (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, qline u * (1 + |u|) ^ N ≤ C := by
  obtain ⟨C, hC0, hC⟩ := auto_bump.decay_poly N 0
  refine ⟨C, hC0, fun u => ?_⟩
  have h := hC ((1 / 2 : ℝ) + u * I) (by simp)
  rw [lap_auto_line, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
  have hu : |u| ≤ ‖(((1 / 2 : ℝ) : ℂ) + u * I)‖ := by
    have := Complex.abs_im_le_norm (((1 / 2 : ℝ) : ℂ) + u * I)
    simpa using this
  have hq := qline_nonneg u
  calc qline u * (1 + |u|) ^ N ≤ rline u ^ 2 * (1 + ‖(((1 / 2 : ℝ) : ℂ) + u * I)‖) ^ N := by
        unfold qline
        gcongr
    _ ≤ C := h

lemma qline_integrable_mul (N : ℕ) :
    Integrable fun u : ℝ => qline u * (1 + u ^ 2) ^ N := by
  obtain ⟨C, hC0, hC⟩ := qline_decay (2 * N + 2)
  have hc : Continuous fun u : ℝ => qline u * (1 + u ^ 2) ^ N :=
    qline_continuous.mul (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (qline_nonneg u) (by positivity))]
  have h1 : (1 + u ^ 2) ^ N * (1 + u ^ 2) ≤ (1 + |u|) ^ (2 * N + 2) := by
    have : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
    calc (1 + u ^ 2) ^ N * (1 + u ^ 2) = (1 + u ^ 2) ^ (N + 1) := by ring
      _ ≤ ((1 + |u|) ^ 2) ^ (N + 1) := by gcongr
      _ = (1 + |u|) ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
  have h2 := hC u
  have hp : 0 < 1 + u ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hp]
  calc qline u * (1 + u ^ 2) ^ N * (1 + u ^ 2) = qline u * ((1 + u ^ 2) ^ N * (1 + u ^ 2)) := by
        ring
    _ ≤ qline u * (1 + |u|) ^ (2 * N + 2) := by gcongr; exact qline_nonneg u
    _ ≤ C := h2

lemma qline_integral_pos : 0 < ∫ u, qline u := by
  have hi : Integrable qline := by simpa using qline_integrable_mul 0
  rw [integral_pos_iff_support_of_nonneg qline_nonneg hi]
  have ho : IsOpen (Function.support qline) := qline_continuous.isOpen_support
  have h0 : (0 : ℝ) ∈ Function.support qline := by
    simp only [Function.mem_support, qline]
    exact (pow_pos rline_zero 2).ne'
  exact ho.measure_pos volume ⟨0, h0⟩

def kfun (W : ℝ) (ξ : ℝ) : ℂ := (W : ℂ) * auto (W * ξ)

lemma auto_support : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0 := auto_bump.exists_support

lemma kfun_zero {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) {ξ : ℝ}
    (hξ : ρ / W < |ξ|) : kfun W ξ = 0 := by
  rw [kfun, hρ, mul_zero]
  rw [abs_mul, abs_of_pos hW]
  rwa [div_lt_iff₀ hW, mul_comm] at hξ

lemma kfun_bump {W : ℝ} (hW : 0 < W) : Bump (kfun W) := by
  obtain ⟨ρ, hρ0, hρ⟩ := auto_support
  refine ⟨contDiff_const.mul (auto_bump.smooth.comp (contDiff_const.mul contDiff_id)), ?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := -(ρ / W)) (b := ρ / W)) fun ξ hξ => ?_
  apply kfun_zero hρ hW
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

lemma lap_kfun {W : ℝ} (hW : 0 < W) (s : ℂ) :
    lap (kfun W) s = lap auto (1 / 2 + (s - 1 / 2) / W) := by
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  set g : ℝ → ℂ := fun u => auto u * cexp ((s - 1 / 2) / W * u) with hg
  have e : ∀ ξ : ℝ, kfun W ξ * cexp ((s - 1 / 2) * ξ) = (W : ℂ) * g (W * ξ) := by
    intro ξ
    simp only [kfun, hg]
    push_cast
    rw [mul_assoc]
    congr 3
    field_simp
  rw [lap, lap]
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left g W, abs_inv, abs_of_pos hW]
  rw [Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ hW', one_mul]
  congr 1
  funext u
  simp only [hg]
  congr 2
  ring

lemma lap_mod (f : ℝ → ℂ) (Y : ℝ) (s : ℂ) :
    lap (fun ξ => f ξ * cexp (-(Y : ℂ) * ξ * I)) s = lap f (s - Y * I) := by
  rw [lap, lap]
  congr 1
  funext ξ
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end Selberg.Explicit
