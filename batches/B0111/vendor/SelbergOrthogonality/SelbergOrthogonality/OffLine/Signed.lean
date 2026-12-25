module

public import SelbergOrthogonality.Reflection
public import SelbergOrthogonality.OscillationMellinWindow
public import SelbergOrthogonality.OscillationInversion
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set Filter

namespace Selberg

def signedWindow (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) : ℂ :=
  (ψ (x / Z) : ℂ) * Complex.exp (((-(π * d * x ^ (2 / d) - β) : ℝ) : ℂ) * Complex.I)

def SignedMean (a : Coeff) (d τ : ℝ) : Prop :=
  ∃ (ψ : ℝ → ℝ) (β c : ℝ), (∀ n : ℕ, ContDiff ℝ n ψ) ∧ tsupport ψ ⊆ Ioo 1 2 ∧ 0 < c ∧
    ∀ᶠ Z : ℝ in atTop, c * Z ^ (1 - τ) ≤ (∑' n : ℕ, a n * signedWindow d β ψ Z n).re

def signedWindowSign (sgn : Bool) (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) : ℂ :=
  (ψ (x / Z) : ℂ) * Complex.exp ((((if sgn then -(Real.pi * d * x ^ (2 / d) - β)
    else (Real.pi * d * x ^ (2 / d) - β)) : ℝ) : ℂ) * Complex.I)

def SignedMeanSign (sgn : Bool) (a : Coeff) (d τ : ℝ) : Prop :=
  ∃ (ψ : ℝ → ℝ) (β c : ℝ), (∀ n : ℕ, ContDiff ℝ n ψ) ∧ tsupport ψ ⊆ Set.Ioo 1 2 ∧ 0 < c ∧
    ∀ᶠ Z : ℝ in atTop, c * Z ^ (1 - τ) ≤ (∑' n : ℕ, a n * signedWindowSign sgn d β ψ Z n).re

theorem signedWindowSign_false (d β : ℝ) (ψ : ℝ → ℝ) (Z x : ℝ) :
    signedWindowSign false d β ψ Z x = starRingEnd ℂ (signedWindow d β ψ Z x) := by
  unfold signedWindowSign signedWindow
  simp [← Complex.exp_conj]
  left
  congr 1
  ring

theorem signedMeanSign_true_iff {a : Coeff} {d τ : ℝ} :
    SignedMeanSign true a d τ ↔ SignedMean a d τ := Iff.rfl

def SignedAtBoth (a : Coeff) : Prop :=
  ∃ d : ℕ, HasDegree a d ∧ ∀ sgn : Bool, SignedMeanSign sgn a d (tau d)

def SignedAt (a : Coeff) : Prop :=
  ∃ d : ℕ, HasDegree a d ∧ SignedMean a d (tau d)

theorem signedWindow_mellin {d β Z σ t : ℝ} (hZ : 0 < Z) {ψ : ℝ → ℝ}
    (hsupp : Function.support ψ ⊆ Ioo (1 : ℝ) 2) :
    mellin (signedWindow d β ψ Z) (line σ t) =
      (Z : ℂ) ^ line σ t * (phaseUnit β *
        oscillationLogIntegral ψ σ (2/d) (-(π * d * Z ^ (2/d))) t) := by
  let f := signedWindow d β ψ Z
  let s := line σ t
  let q := 2/d
  let T := -(π * d * Z ^ (2/d))
  have hscale : mellin f s = (Z : ℂ)^s * mellin (fun y => f (Z*y)) s := by
    rw [mellin_comp_mul_left _ _ hZ, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr hZ.ne'), add_neg_cancel, Complex.cpow_zero, one_mul]
  change mellin f s = (Z : ℂ)^s * (phaseUnit β * oscillationLogIntegral ψ σ q T t)
  rw [hscale]
  congr 1
  unfold mellin
  rw [← integral_comp_exp]
  let g (u : ℝ) := phaseUnit β *
    ((oscillationLogAmplitude ψ σ u : ℂ) * phaseUnit (oscillationLogPhase q T t u))
  have he (u : ℝ) : exp u • ((exp u : ℂ) ^ (s - 1) • f (Z*exp u)) = g u := by
    have hc : (exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos u).ne'
    have hexp : (exp u : ℂ) * (exp u : ℂ)^(s-1) =
        (exp (σ*u) : ℂ) * phaseUnit (t*u) := by
      rw [Complex.cpow_def_of_ne_zero hc, ← Complex.ofReal_log (exp_pos u).le, log_exp,
        Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp, phaseUnit, ← Complex.exp_add]
      congr 1
      unfold s line
      push_cast
      ring
    have hpow : (Z * exp u) ^ (2/d) = Z^(2/d) * exp (q*u) := by
      rw [mul_rpow hZ.le (exp_pos u).le, ← exp_mul, mul_comm u]
    have h1 : phaseUnit (t*u) * Complex.exp (((-(π * d * (Z^(2/d) * exp (q*u)) - β) : ℝ) : ℂ)
        * Complex.I) = phaseUnit β * phaseUnit (oscillationLogPhase q T t u) := by
      unfold phaseUnit oscillationLogPhase
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [T, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sub]
      ring
    rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, hexp]
    unfold f signedWindow g oscillationLogAmplitude
    rw [mul_div_cancel_left₀ _ hZ.ne', hpow, Complex.ofReal_mul]
    linear_combination ((ψ (exp u) : ℂ) * (exp (σ*u) : ℂ)) * h1
  simp_rw [he]
  have hsuppg : Function.support g ⊆ Ioc (0:ℝ) (log 2) := by
    intro u hu
    have hu' : ψ (exp u) ≠ 0 := by
      intro hv
      apply hu
      simp [g, oscillationLogAmplitude, hv]
    obtain ⟨h₁, h₂⟩ := hsupp hu'
    refine ⟨?_, ?_⟩
    · exact exp_lt_exp.mp (by simpa only [exp_zero] using h₁)
    · exact (exp_lt_exp.mp (by simpa only [exp_log (by norm_num : (0 : ℝ)<2)] using h₂)).le
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsuppg]
  unfold g
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem norm_signedWindow_mellin {d β Z σ t : ℝ} (hZ : 0 < Z) {ψ : ℝ → ℝ}
    (hsupp : Function.support ψ ⊆ Ioo (1 : ℝ) 2) :
    ‖mellin (signedWindow d β ψ Z) (line σ t)‖ =
      Z^σ * ‖oscillationLogIntegral ψ σ (2/d) (-(π * d * Z ^ (2/d))) t‖ := by
  rw [signedWindow_mellin hZ hsupp, norm_mul, norm_mul, phaseUnit_norm, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hZ, line_re]

theorem logAmplitude_props {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ : ℝ) :
    let A := oscillationLogAmplitude ψ σ
    ContDiff ℝ 2 A ∧ A 0 = 0 ∧ A (log 2) = 0 ∧ deriv A 0 = 0 ∧ deriv A (log 2) = 0 := by
  intro A
  have hA : ContDiff ℝ 2 A :=
    (hψ.comp Real.contDiff_exp).mul (Real.contDiff_exp.comp (by fun_prop))
  have hzero (x : ℝ) (hx : exp x ∉ tsupport ψ) : A x = 0 ∧ deriv A x = 0 := by
    have hf : ψ (exp x) = 0 := Function.notMem_support.mp
      (fun hh => hx (subset_tsupport ψ hh))
    have hj : HasDerivAt A 0 x := by
      have h₁ := (HasDerivAt.of_notMem_tsupport hx).comp x (Real.hasDerivAt_exp x)
      have h₂ := ((hasDerivAt_id x).const_mul σ).exp
      convert h₁.mul h₂ using 1
      · rfl
      · simp [hf]
    exact ⟨by simp [A, oscillationLogAmplitude, hf], hj.deriv⟩
  have h0 := hzero 0 (fun h => by have hh := hsupp h; simp at hh)
  have h2 := hzero (log 2) (fun h => by
    have hh := hsupp h
    rw [exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    exact (lt_irrefl (2 : ℝ)) hh.2)
  exact ⟨hA, h0.1, h2.1, h0.2, h2.2⟩

theorem logIntegral_central {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t : ℝ, T ≠ 0 →
      ‖oscillationLogIntegral ψ σ q T t‖ ≤ C / √|T| := by
  obtain ⟨hA, h0, h2, h0', h2'⟩ := logAmplitude_props hψ hsupp σ
  have hA₂ : ContDiff ℝ 0 (deriv (deriv (oscillationLogAmplitude ψ σ))) :=
    (hA.deriv' (n := 1)).deriv'
  obtain ⟨C, K, hC, hK, hn, -⟩ := oscillation_log_window_bounds (log_nonneg (by norm_num)) hq
    (fun x _ => (hA.differentiable (by decide) x).hasDerivAt)
    (fun x _ => (hA.differentiable_deriv_two x).hasDerivAt) hA₂.continuous.continuousOn
    ⟨h0, h2, h0', h2'⟩
  refine ⟨C, hC, fun T t hT => ?_⟩
  rcases hT.lt_or_gt with hT | hT
  · have he (u : ℝ) : oscillationLogPhase q T t u = -(oscillationLogPhase q (-T) (-t) u) := by
      unfold oscillationLogPhase; ring
    have h := hn (-T) (-t) (by linarith)
    unfold oscillationLogIntegral at h ⊢
    simp_rw [he]
    rw [norm_oscillation_neg, abs_of_neg hT]
    exact h
  · rw [abs_of_pos hT]
    exact hn T t hT

theorem logIntegral_nonstationary {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ : ℝ) {q : ℝ} (hq : 0 < q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T t D : ℝ, 0 < D → |T| ≤ L*D →
      (∀ u ∈ Icc 0 (log 2), D ≤ |t + T*q*exp (q*u)|) →
      ‖oscillationLogIntegral ψ σ q T t‖ ≤ C / D^2 := by
  obtain ⟨hA, h0, h2, h0', h2'⟩ := logAmplitude_props hψ hsupp σ
  let A := oscillationLogAmplitude ψ σ
  have hA₂ : ContDiff ℝ 0 (deriv (deriv A)) := (hA.deriv' (n := 1)).deriv'
  have hb : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuous.continuousOn (s := Icc 0 (log 2)))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hA.continuous_deriv (by decide)).continuousOn (s := Icc 0 (log 2)))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA₂.continuous.continuousOn (s := Icc 0 (log 2)))
  have hm₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (left_mem_Icc.mpr hb))
  have hm₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (left_mem_Icc.mpr hb))
  have hm₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 (left_mem_Icc.mpr hb))
  let E := exp (q * log 2)
  let K₂ := L*q^2*E
  let K₃ := L*q^3*E
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, E]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃, E]; positivity
  refine ⟨(M₂ + 3*M₁*K₂ + M₀*K₃ + 3*M₀*K₂^2) * (log 2 - 0), by positivity, ?_⟩
  intro T t D hD hTD hder
  let p₁ (x : ℝ) := t + T*q*exp (q*x)
  let p₂ (x : ℝ) := T*q^2*exp (q*x)
  let p₃ (x : ℝ) := T*q^3*exp (q*x)
  have hp (x : ℝ) : HasDerivAt (oscillationLogPhase q T t) (p₁ x) x := by
    have h := ((hasDerivAt_id x).const_mul t).add
      (((hasDerivAt_id x).const_mul q).exp.const_mul T)
    convert h using 1
    · rfl
    · dsimp [p₁]; ring
  have hp₁ (x : ℝ) : HasDerivAt p₁ (p₂ x) x := by
    have h := ((hasDerivAt_id x).const_mul q).exp.const_mul (T*q) |>.const_add t
    convert h using 1
    · rfl
    · change T*q^2*exp (q*x) = T*q*(exp (q*x)*(q*1))
      ring
  have hp₂ (x : ℝ) : HasDerivAt p₂ (p₃ x) x := by
    have h := ((hasDerivAt_id x).const_mul q).exp.const_mul (T*q^2)
    convert h using 1
    · rfl
    · change T*q^3*exp (q*x) = T*q^2*(exp (q*x)*(q*1))
      ring
  have hc : ContinuousOn p₃ (Icc 0 (log 2)) := by unfold p₃; fun_prop
  have hexp (x : ℝ) (hx : x ∈ Icc 0 (log 2)) : exp (q*x) ≤ E :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hq.le)
  have hbd (x : ℝ) (hx : x ∈ Icc 0 (log 2)) : |p₂ x| ≤ K₂*D ∧ |p₃ x| ≤ K₃*D := by
    have hT : |T| * exp (q*x) ≤ L*D*E :=
      mul_le_mul hTD (hexp x hx) (exp_pos _).le (by positivity)
    constructor
    · rw [show p₂ x = T*(q^2*exp (q*x)) by dsimp [p₂]; ring, abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ q^2*exp (q*x))]
      dsimp [K₂]
      nlinarith [sq_nonneg q]
    · rw [show p₃ x = T*(q^3*exp (q*x)) by dsimp [p₃]; ring, abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ q^3*exp (q*x))]
      dsimp [K₃]
      have hq3 : 0 ≤ q^3 := by positivity
      nlinarith
  exact oscillatory_nonstationary_tail hb hD hm₀ hm₁ hm₂ hK₂ hK₃
    (fun x _ => (hA.differentiable (by decide) x).hasDerivAt)
    (fun x _ => (hA.differentiable_deriv_two x).hasDerivAt) hA₂.continuous.continuousOn
    (fun x _ => hp x) (fun x _ => hp₁ x) (fun x _ => hp₂ x) hc ⟨h0, h2, h0', h2'⟩
    (fun x hx => ⟨by simpa only [Real.norm_eq_abs] using hM₀ x hx,
      by simpa only [Real.norm_eq_abs] using hM₁ x hx,
      by simpa only [Real.norm_eq_abs] using hM₂ x hx, hder x hx, hbd x hx⟩)

end Selberg
