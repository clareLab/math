module

public import SelbergOrthogonality.TwistPrimitive.WindowTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology ContDiff FourierTransform Convolution

namespace Selberg.Explicit

def box (a : ℝ) : ℝ → ℂ := indicator (Icc (-a) a) (fun _ => ((2 * a : ℝ) : ℂ)⁻¹)

lemma box_zero_of {a ξ : ℝ} (h : a < |ξ|) : box a ξ = 0 := by
  apply indicator_of_notMem
  intro hm
  exact absurd (abs_le.2 ⟨by linarith [hm.1], hm.2⟩) (not_le.2 h)

lemma box_integrable (a : ℝ) : Integrable (box a) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

lemma box_hasCompactSupport (a : ℝ) : HasCompactSupport (box a) :=
  HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) fun _ hξ =>
    indicator_of_notMem hξ _

lemma lap_box_line {a : ℝ} (ha : 0 < a) (t : ℝ) :
    lap (box a) ((1 / 2 : ℝ) + t * I) = (Real.sinc (a * t) : ℂ) := by
  have e1 : ∀ ξ : ℝ, (((1 / 2 : ℝ) : ℂ) + t * I - 1 / 2) * ξ = (t * I) * ξ := by
    intro ξ; push_cast; ring
  simp only [lap, box, e1]
  have e2 : (fun ξ : ℝ => indicator (Icc (-a) a) (fun _ => ((2 * a : ℝ) : ℂ)⁻¹) ξ *
      cexp (t * I * ξ)) = indicator (Icc (-a) a) (fun ξ => ((2 * a : ℝ) : ℂ)⁻¹ *
      cexp (t * I * ξ)) := by
    funext ξ
    by_cases h : ξ ∈ Icc (-a) a
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [e2, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  by_cases ht : t = 0
  · subst ht
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      mul_zero, Real.sinc_zero, ofReal_one, real_smul, sub_neg_eq_add, mul_one]
    have : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    push_cast
    field_simp
    norm_num
  · have hc : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht) I_ne_zero
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' ht)]
    have e3 : cexp (t * I * a) - cexp (t * I * (-a : ℝ)) = 2 * I * Complex.sin (a * t) := by
      rw [Complex.sin, show (t : ℂ) * I * a = (a * t : ℂ) * I by ring,
        show (t : ℂ) * I * ((-a : ℝ) : ℂ) = -((a * t : ℂ) * I) by push_cast; ring]
      field_simp
      simp only [I_sq]
      ring
    rw [e3]
    push_cast
    have : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    field_simp

lemma norm_box_integral {a : ℝ} (ha : 0 < a) : ∫ ξ, ‖box a ξ‖ = 1 := by
  have e : (fun ξ => ‖box a ξ‖) = indicator (Icc (-a) a) (fun _ => (2 * a)⁻¹) := by
    funext ξ
    by_cases h : ξ ∈ Icc (-a) a
    · simp [box, indicator_of_mem h, abs_of_pos ha]
    · simp [box, indicator_of_notMem h]
  rw [e, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

lemma bump_integrable {f : ℝ → ℂ} (hf : Bump f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.supp

lemma conv_bump {f : ℝ → ℂ} (hf : Bump f) (a : ℝ) :
    Bump (f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) :=
  ⟨hf.supp.contDiff_convolution_left _ hf.smooth (box_integrable a).locallyIntegrable,
    hf.supp.convolution _ (box_hasCompactSupport a)⟩

lemma conv_zero_of {f : ℝ → ℂ} {R a : ℝ} (hR : ∀ ξ, R < |ξ| → f ξ = 0) {ξ : ℝ}
    (hξ : R + a < |ξ|) : (f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) ξ = 0 := by
  rw [convolution_def]
  have h : ∀ t, (ContinuousLinearMap.mul ℝ ℂ) (f t) (box a (ξ - t)) = 0 := by
    intro t
    by_cases ht : R < |t|
    · simp [hR t ht]
    · have h1 : a < |ξ - t| := by
        have := abs_sub_abs_le_abs_sub ξ t
        push Not at ht
        linarith
      simp [box_zero_of h1]
  simp [h]

def tower (h₀ : ℝ → ℂ) (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => h₀
  | n + 1 => tower h₀ a n ⋆[ContinuousLinearMap.mul ℝ ℂ] box a

lemma tower_succ (h₀ : ℝ → ℂ) (a : ℝ) (n : ℕ) :
    tower h₀ a (n + 1) = tower h₀ a n ⋆[ContinuousLinearMap.mul ℝ ℂ] box a := rfl

lemma tower_bump {h₀ : ℝ → ℂ} (hb : Bump h₀) (a : ℝ) : ∀ n, Bump (tower h₀ a n)
  | 0 => hb
  | n + 1 => conv_bump (tower_bump hb a n) a

lemma tower_zero_of {h₀ : ℝ → ℂ} {R a : ℝ} (hR : ∀ ξ, R < |ξ| → h₀ ξ = 0) :
    ∀ n : ℕ, ∀ ξ, R + n * a < |ξ| → tower h₀ a n ξ = 0
  | 0 => fun ξ hξ => hR ξ (by simpa using hξ)
  | n + 1 => fun ξ hξ => by
    rw [tower_succ]
    refine conv_zero_of (tower_zero_of hR n) ?_
    push_cast at hξ
    linarith

lemma lap_conv_line {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    lap (f ⋆[ContinuousLinearMap.mul ℝ ℂ] g) ((1 / 2 : ℝ) + t * I) =
      lap f ((1 / 2 : ℝ) + t * I) * lap g ((1 / 2 : ℝ) + t * I) := by
  have e : (f ⋆[ContinuousLinearMap.mul ℝ ℂ] g) = (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) := by
    funext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [lap_line_fourier, lap_line_fourier, lap_line_fourier, e,
    Real.fourier_mul_convolution_eq hf hg]

lemma lap_tower_line {h₀ : ℝ → ℂ} (hb : Bump h₀) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∀ n : ℕ, lap (tower h₀ a n) ((1 / 2 : ℝ) + t * I) =
      lap h₀ ((1 / 2 : ℝ) + t * I) * (Real.sinc (a * t) : ℂ) ^ n
  | 0 => by simp [tower]
  | n + 1 => by
    rw [tower_succ, lap_conv_line (bump_integrable (tower_bump hb a n)) (box_integrable a),
      lap_tower_line hb ha t n, lap_box_line ha, pow_succ, mul_assoc]

lemma deriv_conv {f : ℝ → ℂ} (hf : Bump f) (a : ℝ) :
    deriv (f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) =
      (deriv f) ⋆[ContinuousLinearMap.mul ℝ ℂ] box a := by
  funext x
  exact (hf.supp.hasDerivAt_convolution_left _ (hf.smooth.of_le (by simp))
    (box_integrable a).locallyIntegrable x).deriv

lemma iterate_deriv_conv {f : ℝ → ℂ} (hf : Bump f) (a : ℝ) : ∀ j : ℕ,
    deriv^[j] (f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) =
      (deriv^[j] f) ⋆[ContinuousLinearMap.mul ℝ ℂ] box a
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_deriv_conv hf a j,
      deriv_conv (hf.iterate j)]

lemma integral_norm_conv_le {f : ℝ → ℂ} (hf : Integrable f) {a : ℝ} (ha : 0 < a) :
    ∫ x, ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) x‖ ≤ ∫ x, ‖f x‖ := by
  set F : ℝ → ℝ := fun t => ‖f t‖ with hF'
  set G : ℝ → ℝ := fun t => ‖box a t‖ with hG'
  have hF : Integrable F := hf.norm
  have hG : Integrable G := (box_integrable a).norm
  have hpt : ∀ x, ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) x‖ ≤
      (F ⋆[ContinuousLinearMap.mul ℝ ℝ] G) x := by
    intro x
    rw [convolution_def, convolution_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    simp [F, G]
  calc ∫ x, ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ] box a) x‖
      ≤ ∫ x, (F ⋆[ContinuousLinearMap.mul ℝ ℝ] G) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          (hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG)
          (Eventually.of_forall hpt)
    _ = (∫ x, F x) * ∫ x, G x := by
        rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hF hG]
        rfl
    _ = ∫ x, ‖f x‖ := by rw [hG', norm_box_integral ha, mul_one]

lemma tower_L1 {h₀ : ℝ → ℂ} (hb : Bump h₀) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ n : ℕ, ∫ ξ, ‖deriv^[j] (tower h₀ a n) ξ‖ ≤ ∫ ξ, ‖deriv^[j] h₀ ξ‖
  | 0 => le_rfl
  | n + 1 => by
    rw [tower_succ, iterate_deriv_conv (tower_bump hb a n) a j]
    exact (integral_norm_conv_le (bump_integrable ((tower_bump hb a n).iterate j)) ha).trans
      (tower_L1 hb ha j n)

lemma sinc_le_of_pos {u : ℝ} (h1 : 1 / 8 ≤ u) : |Real.sinc u| ≤ 1 - 1 / 500 := by
  have hu : 0 < u := by linarith
  have hpi := Real.two_le_pi
  rw [Real.sinc_of_ne_zero hu.ne', abs_div, abs_of_pos hu, div_le_iff₀ hu]
  rcases le_or_gt u 1 with h | h
  · have hb := Real.sin_bound (x := u) (by rw [abs_of_pos hu]; exact h)
    rw [abs_of_pos hu] at hb
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith)
    rw [abs_of_nonneg hs]
    have h5 : u ^ 5 ≤ u ^ 3 := pow_le_pow_of_le_one hu.le h (by norm_num)
    have h3 : (1 / 8) ^ 2 * u ≤ u ^ 3 := by
      have h2 : (1 / 8 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      nlinarith
    nlinarith [abs_le.1 hb]
  rcases le_or_gt u 2 with h' | h'
  · have e : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have hs1 : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (by linarith)
    have hc0 : 0 ≤ Real.cos (u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcb := Real.cos_bound (x := u / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : (0 : ℝ) < u / 2)] at hcb
    have hc1 : Real.cos (u / 2) ≤ 1 - 43 / 384 := by
      have h4 : (u / 2) ^ 4 ≤ (u / 2) ^ 2 :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
      have h2 : (1 / 2) ^ 2 ≤ (u / 2) ^ 2 := by nlinarith
      nlinarith [abs_le.1 hcb]
    have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith)
    rw [abs_of_nonneg hsu, e]
    nlinarith [mul_le_mul hs1 hc1 hc0 (by linarith)]
  · calc |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      _ ≤ (1 - 1 / 500) * u := by nlinarith

lemma abs_sinc_le {u : ℝ} (h1 : 1 / 8 ≤ |u|) : |Real.sinc u| ≤ 1 - 1 / 500 := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at h1
    exact sinc_le_of_pos h1
  · rw [abs_of_neg h] at h1
    rw [← Real.sinc_neg]
    exact sinc_le_of_pos h1

lemma line_hasDerivAt {G : ℝ → ℂ} (hG : Bump G) (t : ℝ) :
    HasDerivAt (fun t : ℝ => lap G ((1 / 2 : ℝ) + t * I))
      (lap (fun ξ => (ξ : ℂ) * G ξ) ((1 / 2 : ℝ) + t * I) * I) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add ((1 / 2 : ℝ) : ℂ)
  exact (hG.hasDerivAt_lap _).comp t h1

lemma line_decay {G : ℝ → ℂ} (hG : Bump G) (N : ℕ) (t : ℝ) :
    |t| ^ N * ‖lap G ((1 / 2 : ℝ) + t * I)‖ ≤ ∫ ξ, ‖deriv^[N] G ξ‖ := by
  obtain ⟨R, -, hR⟩ := (hG.iterate N).exists_support
  have h := hG.lap_iterate N ((1 / 2 : ℝ) + t * I)
  have e : ((1 / 2 : ℝ) : ℂ) + t * I - 1 / 2 = t * I := by push_cast; ring
  rw [e] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at h2
  rw [h2]
  refine ((hG.iterate N).norm_lap_le hR _).trans (le_of_eq ?_)
  simp

lemma iterate_deriv_zero_of {G : ℝ → ℂ} {R : ℝ} (hR : ∀ ξ, R < |ξ| → G ξ = 0) :
    ∀ N : ℕ, ∀ ξ, R < |ξ| → deriv^[N] G ξ = 0
  | 0 => hR
  | N + 1 => fun ξ hξ => by
    rw [Function.iterate_succ_apply']
    have hopen : IsOpen {x : ℝ | R < |x|} := isOpen_lt continuous_const continuous_abs
    have h : deriv^[N] G =ᶠ[𝓝 ξ] fun _ => 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hξ) fun x hx => iterate_deriv_zero_of hR N x hx
    rw [h.deriv_eq]
    simp

lemma bump_mul_id {G : ℝ → ℂ} (hG : Bump G) : Bump (fun ξ : ℝ => (ξ : ℂ) * G ξ) :=
  ⟨Complex.ofRealCLM.contDiff.mul hG.smooth, hG.supp.mul_left⟩

lemma bump_const_mul {G : ℝ → ℂ} (hG : Bump G) (c : ℂ) : Bump (fun ξ : ℝ => c * G ξ) :=
  ⟨contDiff_const.mul hG.smooth, hG.supp.mul_left⟩

lemma deriv_mul_id {G : ℝ → ℂ} (hG : Bump G) :
    deriv (fun ξ : ℝ => (ξ : ℂ) * G ξ) = fun ξ => G ξ + (ξ : ℂ) * deriv G ξ := by
  funext ξ
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  have h2 : HasDerivAt G (deriv G ξ) ξ := ((hG.smooth.differentiable (by simp)) ξ).hasDerivAt
  have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) * G y) (1 * G ξ + (ξ : ℂ) * deriv G ξ) ξ :=
    h1.mul h2
  rw [h3.deriv]
  ring

lemma iterate_deriv_mul_id {G : ℝ → ℂ} (hG : Bump G) : ∀ N : ℕ,
    deriv^[N + 1] (fun ξ : ℝ => (ξ : ℂ) * G ξ) =
      fun ξ : ℝ => (ξ : ℂ) * deriv^[N + 1] G ξ + ((N : ℂ) + 1) * deriv^[N] G ξ
  | 0 => by
    rw [Function.iterate_one, deriv_mul_id hG]
    funext ξ
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add, one_mul]
    ring
  | N + 1 => by
    rw [Function.iterate_succ_apply', iterate_deriv_mul_id hG N]
    have hA := (bump_mul_id (hG.iterate (N + 1))).smooth.differentiable (by simp)
    have hB := (hG.iterate N).smooth.differentiable (by simp)
    funext ξ
    have hsum : HasDerivAt (fun y : ℝ => (y : ℂ) * deriv^[N + 1] G y +
        ((N : ℂ) + 1) * deriv^[N] G y) (deriv (fun y : ℝ => (y : ℂ) * deriv^[N + 1] G y) ξ +
        ((N : ℂ) + 1) * deriv (deriv^[N] G) ξ) ξ :=
      (hA ξ).hasDerivAt.add ((hB ξ).hasDerivAt.const_mul ((N : ℂ) + 1))
    rw [hsum.deriv, deriv_mul_id (hG.iterate (N + 1))]
    simp only [Function.iterate_succ_apply']
    push_cast
    ring

lemma norm_natCast_add_one (N : ℕ) : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
  rw [show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast
  ring

lemma L1_mul_id_le {G : ℝ → ℂ} (hG : Bump G) (hR : ∀ ξ, 1 < |ξ| → G ξ = 0) (N : ℕ) :
    ∫ ξ, ‖deriv^[N] (fun ξ : ℝ => (ξ : ℂ) * G ξ) ξ‖ ≤
      (∫ ξ, ‖deriv^[N] G ξ‖) + N * ∫ ξ, ‖deriv^[N - 1] G ξ‖ := by
  have pt : ∀ (M : ℕ) (ξ : ℝ), ‖(ξ : ℂ) * deriv^[M] G ξ‖ ≤ ‖deriv^[M] G ξ‖ := by
    intro M ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : 1 < |ξ|
    · simp [iterate_deriv_zero_of hR M ξ h]
    · push Not at h
      exact mul_le_of_le_one_left (norm_nonneg _) h
  cases N with
  | zero =>
    simp only [Function.iterate_zero, id_eq, CharP.cast_eq_zero, zero_mul, add_zero]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (bump_integrable hG).norm (Eventually.of_forall fun ξ => pt 0 ξ)
  | succ N =>
    rw [iterate_deriv_mul_id hG N, Nat.add_sub_cancel]
    have i1 := (bump_integrable (hG.iterate (N + 1))).norm
    have i2 := (bump_integrable (hG.iterate N)).norm
    calc _ ≤ ∫ ξ, (‖deriv^[N + 1] G ξ‖ + ((N : ℝ) + 1) * ‖deriv^[N] G ξ‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (i1.add (i2.const_mul _)) (Eventually.of_forall fun ξ => ?_)
          refine (norm_add_le _ _).trans (add_le_add (pt (N + 1) ξ) (le_of_eq ?_))
          rw [norm_mul, norm_natCast_add_one]
      _ = (∫ ξ, ‖deriv^[N + 1] G ξ‖) + ((N : ℝ) + 1) * ∫ ξ, ‖deriv^[N] G ξ‖ := by
          rw [integral_add i1 (i2.const_mul _), integral_const_mul]
      _ = _ := by push_cast; ring

lemma lap_const_mul (c : ℂ) (G : ℝ → ℂ) (s : ℂ) : lap (fun ξ => c * G ξ) s = c * lap G s := by
  rw [lap, lap, ← integral_const_mul]
  congr 1
  funext ξ
  ring

lemma lap_line_conj {G : ℝ → ℂ} (hc : ∀ ξ, conj (G ξ) = G ξ) (u : ℝ) :
    conj (lap G ((1 / 2 : ℝ) + u * I)) = lap G ((1 / 2 : ℝ) + ((-u : ℝ) : ℂ) * I) := by
  rw [lap, lap, ← integral_conj]
  congr 1
  funext ξ
  rw [map_mul, hc, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
    Complex.conj_I]
  push_cast
  ring

lemma lap_line_neg {G : ℝ → ℂ} (he : ∀ ξ, G (-ξ) = G ξ) (u : ℝ) :
    lap G ((1 / 2 : ℝ) + ((-u : ℝ) : ℂ) * I) = lap G ((1 / 2 : ℝ) + u * I) := by
  have e : (fun ξ : ℝ => G ξ * cexp ((((1 / 2 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I - 1 / 2) * ξ)) =
      fun ξ => (fun x : ℝ => G x * cexp ((((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I - 1 / 2) * x)) (-ξ) := by
    funext ξ
    simp only
    rw [he]
    congr 2
    push_cast
    ring
  rw [lap, lap, e]
  exact integral_neg_eq_self
    (fun x : ℝ => G x * cexp ((((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I - 1 / 2) * x)) volume

def wr (ξ : ℝ) : ℝ := expNegInvGlue (1 - (4 * ξ) ^ 2)

def wb (ξ : ℝ) : ℂ := (wr ξ : ℂ)

lemma wr_zero_of {ξ : ℝ} (h : 1 / 4 < |ξ|) : wr ξ = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h1 : 1 < |4 * ξ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have : 1 < (4 * ξ) ^ 2 := by
    have := sq_lt_sq' (by linarith [neg_abs_le (4 * ξ), abs_nonneg (4 * ξ)]) h1
    simpa [sq_abs] using this
  linarith

lemma wb_zero_of {ξ : ℝ} (h : 1 / 4 < |ξ|) : wb ξ = 0 := by
  simp [wb, wr_zero_of h]

lemma wr_hasCompactSupport : HasCompactSupport wr := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 4)) (b := 1 / 4)) fun ξ hξ => ?_
  apply wr_zero_of
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

lemma wr_contDiff : ContDiff ℝ ∞ wr := expNegInvGlue.contDiff.comp (by fun_prop)

lemma wb_bump : Bump wb :=
  ⟨Complex.ofRealCLM.contDiff.comp wr_contDiff,
    wr_hasCompactSupport.comp_left Complex.ofReal_zero⟩

lemma wb_conj (ξ : ℝ) : conj (wb ξ) = wb ξ := by simp [wb]

lemma wb_neg (ξ : ℝ) : wb (-ξ) = wb ξ := by simp [wb, wr]

def cw : ℝ := ∫ ξ, wr ξ

lemma cw_pos : 0 < cw :=
  wr_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero wr_hasCompactSupport
    (fun ξ => expNegInvGlue.nonneg _) (x := 0) (by simp [wr])

def what (t : ℝ) : ℝ := (lap wb ((1 / 2 : ℝ) + t * I)).re

lemma lap_wb_line (t : ℝ) : lap wb ((1 / 2 : ℝ) + t * I) = (what t : ℂ) := by
  have h : conj (lap wb ((1 / 2 : ℝ) + t * I)) = lap wb ((1 / 2 : ℝ) + t * I) := by
    rw [lap_line_conj wb_conj, lap_line_neg wb_neg]
  exact (Complex.conj_eq_iff_re.mp h).symm

lemma what_neg (t : ℝ) : what (-t) = what t := by
  simp only [what]
  rw [lap_line_neg wb_neg]

lemma what_zero : what 0 = cw := by
  simp only [what, lap, ofReal_zero, zero_mul, add_zero]
  have e : ∀ ξ : ℝ, wb ξ * cexp ((((1 / 2 : ℝ) : ℂ) - 1 / 2) * ξ) = (wr ξ : ℂ) := by
    intro ξ
    have : (((1 / 2 : ℝ) : ℂ) - 1 / 2) = 0 := by push_cast; ring
    rw [this, zero_mul, Complex.exp_zero, mul_one, wb]
  simp_rw [e]
  rw [integral_complex_ofReal, ofReal_re, cw]

lemma what_continuous : Continuous what :=
  Complex.continuous_re.comp (wb_bump.differentiable.continuous.comp (by fun_prop))

def h0 (ξ : ℝ) : ℂ := (I / (cw : ℂ)) * deriv wb ξ

lemma h0_bump : Bump h0 := bump_const_mul wb_bump.diff _

lemma h0_zero_of {ξ : ℝ} (h : 1 / 4 < |ξ|) : h0 ξ = 0 := by
  have := iterate_deriv_zero_of (fun ξ (h : 1 / 4 < |ξ|) => wb_zero_of h) 1 ξ h
  simp only [Function.iterate_one] at this
  simp [h0, this]

lemma lap_h0_line (t : ℝ) : lap h0 ((1 / 2 : ℝ) + t * I) = ((t / cw * what t : ℝ) : ℂ) := by
  have h1 := wb_bump.lap_deriv ((1 / 2 : ℝ) + t * I)
  have e : ((1 / 2 : ℝ) : ℂ) + t * I - 1 / 2 = t * I := by push_cast; ring
  rw [e, lap_wb_line] at h1
  have h2 : lap (deriv wb) ((1 / 2 : ℝ) + t * I) = -(t * I * what t) := by rw [h1]; ring
  show lap (fun ξ => (I / (cw : ℂ)) * deriv wb ξ) _ = _
  rw [lap_const_mul, h2]
  have hc : (cw : ℂ) ≠ 0 := ofReal_ne_zero.2 cw_pos.ne'
  push_cast
  field_simp
  rw [I_sq]
  ring

def famH (T : ℕ) : ℝ → ℂ := tower h0 (1 / (8 * T)) (2 * T)

def famR (T : ℕ) (t : ℝ) : ℝ := t / cw * what t * Real.sinc (t / (8 * T)) ^ (2 * T)

lemma famH_bump (T : ℕ) : Bump (famH T) := tower_bump h0_bump _ _

lemma famH_zero_of (T : ℕ) {ξ : ℝ} (h : 1 / 2 < |ξ|) : famH T ξ = 0 := by
  refine tower_zero_of (fun ξ (h : 1 / 4 < |ξ|) => h0_zero_of h) (2 * T) ξ ?_
  have hb : ((2 * T : ℕ) : ℝ) * (1 / (8 * T)) ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · have : (0 : ℝ) < T := by exact_mod_cast h0
      apply le_of_eq
      push_cast
      field_simp
      ring
  linarith

lemma famH_zero_of_log (T : ℕ) {ξ : ℝ} (h : Real.log 2 ≤ |ξ|) : famH T ξ = 0 :=
  famH_zero_of T (by linarith [Real.log_two_gt_d9])

lemma lap_famH_line {T : ℕ} (hT : 0 < T) (t : ℝ) :
    lap (famH T) ((1 / 2 : ℝ) + t * I) = (famR T t : ℂ) := by
  have ha : (0 : ℝ) < 1 / (8 * T) := by
    have : (0 : ℝ) < T := by exact_mod_cast hT
    positivity
  rw [famH, lap_tower_line h0_bump ha t, lap_h0_line, famR]
  rw [show 1 / (8 * (T : ℝ)) * t = t / (8 * T) by ring]
  push_cast
  ring

lemma famR_neg (T : ℕ) (t : ℝ) : famR T (-t) = -famR T t := by
  simp only [famR, what_neg, neg_div, Real.sinc_neg]
  ring

lemma hasDerivAt_mul_self {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  have : t ≠ 0 := ht
  field_simp
  ring

lemma famR_hasDerivAt_zero {T : ℕ} : HasDerivAt (famR T) 1 0 := by
  have hc : ContinuousAt (fun t => what t / cw * Real.sinc (t / (8 * T)) ^ (2 * T)) 0 :=
    ((what_continuous.div_const _).mul
      ((Real.continuous_sinc.comp (continuous_id.div_const _)).pow _)).continuousAt
  have h := hasDerivAt_mul_self hc
  have e : (fun t => t * (what t / cw * Real.sinc (t / (8 * T)) ^ (2 * T))) = famR T := by
    funext t
    simp only [famR]
    ring
  rw [e] at h
  convert h using 1
  simp [what_zero, cw_pos.ne']

def famG1 (T : ℕ) : ℝ → ℂ := fun ξ => (ξ : ℂ) * famH T ξ

def famG2 (T : ℕ) : ℝ → ℂ := fun ξ => (ξ : ℂ) * famG1 T ξ

def famR1 (T : ℕ) (t : ℝ) : ℝ := (lap (famG1 T) ((1 / 2 : ℝ) + t * I) * I).re

def famR2 (T : ℕ) (t : ℝ) : ℝ := (lap (famG2 T) ((1 / 2 : ℝ) + t * I) * I * I).re

lemma famG1_bump (T : ℕ) : Bump (famG1 T) := bump_mul_id (famH_bump T)

lemma famG2_bump (T : ℕ) : Bump (famG2 T) := bump_mul_id (famG1_bump T)

lemma famG1_zero_of (T : ℕ) {ξ : ℝ} (h : 1 / 2 < |ξ|) : famG1 T ξ = 0 := by
  simp [famG1, famH_zero_of T h]

lemma hasDerivAt_re_of {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).re) f'.re t := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  exact this

lemma famR_hasDerivAt {T : ℕ} (hT : 0 < T) (t : ℝ) : HasDerivAt (famR T) (famR1 T t) t := by
  have h := hasDerivAt_re_of (line_hasDerivAt (famH_bump T) t)
  have e : (fun t : ℝ => (lap (famH T) ((1 / 2 : ℝ) + t * I)).re) = famR T := by
    funext t
    rw [lap_famH_line hT, ofReal_re]
  rw [e] at h
  exact h

lemma famR1_hasDerivAt (T : ℕ) (t : ℝ) : HasDerivAt (famR1 T) (famR2 T t) t :=
  hasDerivAt_re_of ((line_hasDerivAt (famG1_bump T) t).mul_const I)

def Lam (N : ℕ) : ℝ := ∫ ξ, ‖deriv^[N] h0 ξ‖

lemma Lam_nonneg (N : ℕ) : 0 ≤ Lam N := integral_nonneg fun _ => norm_nonneg _

lemma famH_L1 {T : ℕ} (hT : 0 < T) (N : ℕ) : ∫ ξ, ‖deriv^[N] (famH T) ξ‖ ≤ Lam N := by
  have : (0 : ℝ) < 1 / (8 * T) := by
    have : (0 : ℝ) < T := by exact_mod_cast hT
    positivity
  exact tower_L1 h0_bump this N _

lemma famG1_L1 {T : ℕ} (hT : 0 < T) (N : ℕ) :
    ∫ ξ, ‖deriv^[N] (famG1 T) ξ‖ ≤ Lam N + N * Lam (N - 1) :=
  (L1_mul_id_le (famH_bump T) (fun ξ h => famH_zero_of T (by linarith)) N).trans
    (add_le_add (famH_L1 hT N) (mul_le_mul_of_nonneg_left (famH_L1 hT _) (by positivity)))

lemma famG2_L1 {T : ℕ} (hT : 0 < T) (N : ℕ) :
    ∫ ξ, ‖deriv^[N] (famG2 T) ξ‖ ≤
      (Lam N + N * Lam (N - 1)) + N * (Lam (N - 1) + (N - 1 : ℕ) * Lam (N - 1 - 1)) :=
  (L1_mul_id_le (famG1_bump T) (fun ξ h => famG1_zero_of T (by linarith)) N).trans
    (add_le_add (famG1_L1 hT N) (mul_le_mul_of_nonneg_left (famG1_L1 hT _) (by positivity)))

lemma famR_decay {T : ℕ} (hT : 0 < T) (N : ℕ) (t : ℝ) : |t| ^ N * |famR T t| ≤ Lam N := by
  have h := line_decay (famH_bump T) N t
  rw [lap_famH_line hT, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (famH_L1 hT N)

lemma famR1_decay {T : ℕ} (hT : 0 < T) (N : ℕ) (t : ℝ) :
    |t| ^ N * |famR1 T t| ≤ Lam N + N * Lam (N - 1) := by
  have h := line_decay (famG1_bump T) N t
  have h2 : |famR1 T t| ≤ ‖lap (famG1 T) ((1 / 2 : ℝ) + t * I)‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h.trans (famG1_L1 hT N))

lemma famR2_decay {T : ℕ} (hT : 0 < T) (N : ℕ) (t : ℝ) :
    |t| ^ N * |famR2 T t| ≤
      (Lam N + N * Lam (N - 1)) + N * (Lam (N - 1) + (N - 1 : ℕ) * Lam (N - 1 - 1)) := by
  have h := line_decay (famG2_bump T) N t
  have h2 : |famR2 T t| ≤ ‖lap (famG2 T) ((1 / 2 : ℝ) + t * I)‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h.trans (famG2_L1 hT N))

lemma famR_small {T : ℕ} (hT : 0 < T) {t : ℝ} (ht : (T : ℝ) ≤ |t|) (N : ℕ) :
    |t| ^ N * |famR T t| ≤ Lam N * (1 - 1 / 500) ^ (2 * T) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h0 := line_decay h0_bump N t
  rw [lap_h0_line, Complex.norm_real, Real.norm_eq_abs] at h0
  have hs : |Real.sinc (t / (8 * T))| ≤ 1 - 1 / 500 := by
    apply abs_sinc_le
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * T), le_div_iff₀ (by positivity)]
    linarith
  have e : |famR T t| = |t / cw * what t| * |Real.sinc (t / (8 * T))| ^ (2 * T) := by
    rw [famR, abs_mul, abs_pow]
  rw [e, ← mul_assoc]
  exact mul_le_mul h0 (pow_le_pow_left₀ (abs_nonneg _) hs _) (by positivity) (Lam_nonneg N)

end Selberg.Explicit
