module

public import SelbergOrthogonality.OscillationPhaseBounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ComplexConjugate

namespace Selberg

private theorem norm_unit (p : ℝ) : ‖phaseUnit p‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

private theorem deriv_unit {p p' : ℝ → ℝ} {x : ℝ} (hp : HasDerivAt p (p' x) x) :
    HasDerivAt (fun y => phaseUnit (p y)) ((p' x : ℂ) * Complex.I * phaseUnit (p x)) x := by
  simpa only [phaseUnit, mul_comm (Complex.exp _)] using (hp.ofReal_comp.mul_const Complex.I).cexp

private theorem norm_oscillation_by_parts {a b : ℝ} (hab : a ≤ b)
    {A A' p p' p'' : ℝ → ℝ} (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x)
    (hA' : ContinuousOn A' (Icc a b))
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b)) (hpn : ∀ x ∈ Icc a b, p' x ≠ 0)
    (hAa : A a = 0) (hAb : A b = 0) :
    ‖∫ x in a..b, (A x : ℂ) * phaseUnit (p x)‖ =
      ‖∫ x in a..b, ((A' x / p' x - A x * p'' x / (p' x)^2 : ℝ) : ℂ) *
        phaseUnit (p x)‖ := by
  let B (x : ℝ) := A x / p' x
  let B' (x : ℝ) := A' x / p' x - A x * p'' x / (p' x)^2
  let V (x : ℝ) := phaseUnit (p x)
  let V' (x : ℝ) := (p' x : ℂ) * Complex.I * V x
  have hpc : ContinuousOn p' (Icc a b) := fun x hx => (hp' x hx).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc a b) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B' (Icc a b) := (hA'.div hpc hpn).sub
    ((hAc.mul hp'').div (hpc.pow _) (fun x hx => pow_ne_zero _ (hpn x hx)))
  have hB (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt B (B' x) x := by
    convert (hA x hx).div (hp' x hx) (hpn x hx) using 1
    dsimp [B']
    field_simp
  have hVc : ContinuousOn V (Icc a b) := fun x hx =>
    (deriv_unit (hp x hx)).continuousAt.continuousWithinAt
  have hV'c : ContinuousOn V' (Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn hpc).mul continuousOn_const).mul hVc
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (B x : ℂ)) (u' := fun x => (B' x : ℂ)) (v := V) (v' := V')
    (fun x hx => (hB x (uIcc_of_le hab ▸ hx)).ofReal_comp)
    (fun x hx => deriv_unit (hp x (uIcc_of_le hab ▸ hx)))
    ((uIcc_of_le hab ▸ Complex.continuous_ofReal.comp_continuousOn hBc).intervalIntegrable)
    ((uIcc_of_le hab ▸ hV'c).intervalIntegrable)
  have he : (∫ x in a..b, (B x : ℂ) * V' x) =
      Complex.I * ∫ x in a..b, (A x : ℂ) * V x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    dsimp [B, V']
    rw [Complex.ofReal_div]
    have hn := Complex.ofReal_ne_zero.mpr (hpn x hx)
    field_simp
  rw [he] at hparts
  have hB0a : B a = 0 := by simp [B, hAa]
  have hB0b : B b = 0 := by simp [B, hAb]
  rw [hB0a, hB0b, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, zero_sub] at hparts
  have h := congrArg norm hparts
  rw [norm_mul, Complex.norm_I, one_mul, norm_neg] at h
  exact h

private theorem phase_reciprocal_deriv {A A' A'' p' p'' p''' : ℝ → ℝ} {x : ℝ}
    (hA : HasDerivAt A (A' x) x) (hA' : HasDerivAt A' (A'' x) x)
    (hp' : HasDerivAt p' (p'' x) x) (hp'' : HasDerivAt p'' (p''' x) x) (hn : p' x ≠ 0) :
    HasDerivAt (fun y => A' y / p' y - A y * p'' y / (p' y)^2)
      (A'' x / p' x - 2 * A' x * p'' x / (p' x)^2 -
        A x * p''' x / (p' x)^2 + 2 * A x * (p'' x)^2 / (p' x)^3) x := by
  convert (hA'.div hp' hn).sub ((hA.mul hp'').div (hp'.pow 2) (pow_ne_zero _ hn)) using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem oscillatory_nonstationary_tail {a b M₀ M₁ M₂ K₂ K₃ D : ℝ} (hab : a ≤ b) (hD : 0 < D)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    {A A' A'' p p' p'' p''' : ℝ → ℝ}
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x) (hA' : ∀ x ∈ Icc a b, HasDerivAt A' (A'' x) x)
    (hA'' : ContinuousOn A'' (Icc a b))
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ∀ x ∈ Icc a b, HasDerivAt p'' (p''' x) x)
    (hp''' : ContinuousOn p''' (Icc a b))
    (hzero : A a = 0 ∧ A b = 0 ∧ A' a = 0 ∧ A' b = 0)
    (hbound : ∀ x ∈ Icc a b, |A x| ≤ M₀ ∧ |A' x| ≤ M₁ ∧ |A'' x| ≤ M₂ ∧
      D ≤ |p' x| ∧ |p'' x| ≤ K₂ * D ∧ |p''' x| ≤ K₃ * D) :
    ‖∫ x in a..b, (A x : ℂ) * phaseUnit (p x)‖ ≤
      (M₂ + 3 * M₁ * K₂ + M₀ * K₃ + 3 * M₀ * K₂^2) * (b-a) / D^2 := by
  let B (x : ℝ) := A' x / p' x - A x * p'' x / (p' x)^2
  let B' (x : ℝ) := A'' x / p' x - 2 * A' x * p'' x / (p' x)^2 -
        A x * p''' x / (p' x)^2 + 2 * A x * (p'' x)^2 / (p' x)^3
  have hpn (x : ℝ) (hx : x ∈ Icc a b) : p' x ≠ 0 :=
    abs_pos.mp (hD.trans_le (hbound x hx).2.2.2.1)
  have hpc : ContinuousOn p' (Icc a b) := fun x hx => (hp' x hx).continuousAt.continuousWithinAt
  have hp2c : ContinuousOn p'' (Icc a b) := fun x hx => (hp'' x hx).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc a b) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hA1c : ContinuousOn A' (Icc a b) := fun x hx => (hA' x hx).continuousAt.continuousWithinAt
  have hB' (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt B (B' x) x :=
    phase_reciprocal_deriv (hA x hx) (hA' x hx) (hp' x hx) (hp'' x hx) (hpn x hx)
  have hB'c : ContinuousOn B' (Icc a b) := by
    have hsq (x : ℝ) (hx : x ∈ Icc a b) : (p' x)^2 ≠ 0 := pow_ne_zero _ (hpn x hx)
    have hcu (x : ℝ) (hx : x ∈ Icc a b) : (p' x)^3 ≠ 0 := pow_ne_zero _ (hpn x hx)
    exact (((hA''.div hpc hpn).sub
      (((hA1c.const_mul _).mul hp2c).div (hpc.pow _) hsq)).sub
      ((hAc.mul hp''').div (hpc.pow _) hsq)).add
      (((hAc.const_mul _).mul (hp2c.pow _)).div (hpc.pow _) hcu)
  rw [norm_oscillation_by_parts hab hA hA1c hp hp' hp2c hpn hzero.1 hzero.2.1]
  change ‖∫ x in a..b, (B x : ℂ) * phaseUnit (p x)‖ ≤ _
  have hBa : B a = 0 := by simp [B, hzero.1, hzero.2.2.1]
  have hBb : B b = 0 := by simp [B, hzero.2.1, hzero.2.2.2]
  rw [norm_oscillation_by_parts hab hB' hB'c hp hp' hp2c hpn hBa hBb]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    (M₂ + 3 * M₁ * K₂ + M₀ * K₃ + 3 * M₀ * K₂^2) / D^2) ?_).trans_eq ?_
  · intro x hx'
    have hx : x ∈ Icc a b := by
      rw [uIoc_of_le hab] at hx'
      exact ⟨hx'.1.le, hx'.2⟩
    obtain ⟨ha₀, ha₁, ha₂, hp₁, hp₂, hp₃⟩ := hbound x hx
    rw [norm_mul, norm_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have bd {n : ℕ} {num N : ℝ} (hn : 0 ≤ N) (hnum : |num| ≤ N) :
        |num / (p' x)^n| ≤ N / D^n := by
      rw [abs_div, abs_pow]
      exact div_le_div₀ hn hnum (pow_pos hD _) (pow_le_pow_left₀ hD.le hp₁ _)
    have h01 := bd (n := 1) hM₁ ha₁
    have h02 := bd (n := 2) (show 0 ≤ M₀ * (K₂*D) by positivity)
      (show |A x * p'' x| ≤ M₀ * (K₂*D) by rw [abs_mul]; gcongr)
    have h11 := bd (n := 1) hM₂ ha₂
    have h12 := bd (n := 2) (show 0 ≤ 2 * M₁ * (K₂*D) by positivity)
      (show |2 * A' x * p'' x| ≤ 2 * M₁ * (K₂*D) by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; gcongr)
    have h13 := bd (n := 2) (show 0 ≤ M₀ * (K₃*D) by positivity)
      (show |A x * p''' x| ≤ M₀ * (K₃*D) by rw [abs_mul]; gcongr)
    have h14 := bd (n := 3) (show 0 ≤ 2 * M₀ * (K₂*D)^2 by positivity)
      (show |2 * A x * (p'' x)^2| ≤ 2 * M₀ * (K₂*D)^2 by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        gcongr)
    have hb : |B x| ≤ (M₁ + M₀*K₂) / D := by
      unfold B
      exact (abs_sub _ _).trans ((add_le_add (by simpa only [pow_one] using h01) h02).trans_eq
        (by field_simp))
    have hb' : |B' x| ≤ (M₂ + 2*M₁*K₂ + M₀*K₃ + 2*M₀*K₂^2) / D := by
      unfold B'
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add (by simpa only [pow_one] using h11) h12)) h13))
        h14).trans_eq ?_)
      field_simp
    have h₂ : |B x * p'' x / (p' x)^2| ≤ (M₁+M₀*K₂)*K₂ / D^2 := by
      refine (bd (n := 2) (show 0 ≤ ((M₁+M₀*K₂)/D)*(K₂*D) by positivity) ?_).trans_eq ?_
      · rw [abs_mul]
        exact mul_le_mul hb hp₂ (abs_nonneg _) (by positivity)
      · field_simp
    have h₁ : |B' x / p' x| ≤ (M₂ + 2*M₁*K₂ + M₀*K₃ + 2*M₀*K₂^2) / D^2 := by
      have hh := bd (n := 1) (by positivity) hb'
      simpa only [pow_one, div_div, ← pow_two D] using hh
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

def oscillationLogPhase (q T t u : ℝ) : ℝ := t * u + T * exp (q*u)

theorem oscillation_log_window_bounds {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q)
    {A A' A'' : ℝ → ℝ} (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x)
    (hA' : ∀ x ∈ Icc a b, HasDerivAt A' (A'' x) x) (hA'' : ContinuousOn A'' (Icc a b))
    (hzero : A a = 0 ∧ A b = 0 ∧ A' a = 0 ∧ A' b = 0) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      (∀ T t : ℝ, 0 < T →
        ‖∫ x in a..b, (A x : ℂ) * phaseUnit (oscillationLogPhase q T t x)‖ ≤ C / sqrt T) ∧
      (∀ T t : ℝ, 0 < T → K*T ≤ |t| →
        ‖∫ x in a..b, (A x : ℂ) * phaseUnit (oscillationLogPhase q T t x)‖ ≤ C / t^2) := by
  have hAc : ContinuousOn A (Icc a b) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hA'c : ContinuousOn A' (Icc a b) := fun x hx => (hA' x hx).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'c
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hA''
  have hm₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a (left_mem_Icc.mpr hab))
  have hm₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ a (left_mem_Icc.mpr hab))
  have hm₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ a (left_mem_Icc.mpr hab))
  let s := q^2 * exp (q*a)
  let K := 2*q*exp (q*b)
  let TV := ∫ x in a..b, |A' x|
  let N := (10*M₀ + 2*TV) / sqrt s
  let H := (M₂ + 3*M₁*q + M₀*q^2 + 3*M₀*q^2) * (b-a) * 4
  have hs : 0 < s := by dsimp [s]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let p₁ (T t x : ℝ) := t + T*q*exp (q*x)
  let p₂ (T x : ℝ) := T*q^2*exp (q*x)
  let p₃ (T x : ℝ) := T*q^3*exp (q*x)
  have hp (T t x : ℝ) : HasDerivAt (oscillationLogPhase q T t) (p₁ T t x) x := by
    have h := ((hasDerivAt_id x).const_mul t).add
      (((hasDerivAt_id x).const_mul q).exp.const_mul T)
    convert h using 1
    · rfl
    · dsimp [p₁]; ring
  have hp₁ (T t x : ℝ) : HasDerivAt (p₁ T t) (p₂ T x) x := by
    have h := ((hasDerivAt_id x).const_mul q).exp.const_mul (T*q) |>.const_add t
    convert h using 1
    · rfl
    · change T*q^2*exp (q*x) = T*q*(exp (q*x)*(q*1))
      ring
  have hp₂ (T x : ℝ) : HasDerivAt (p₂ T) (p₃ T x) x := by
    have h := ((hasDerivAt_id x).const_mul q).exp.const_mul (T*q^2)
    convert h using 1
    · rfl
    · change T*q^3*exp (q*x) = T*q^2*(exp (q*x)*(q*1))
      ring
  refine ⟨|N| + |H| + 1, K, by positivity, hK, ?_, ?_⟩
  · intro T t hT
    have hcurv (x : ℝ) (hx : x ∈ Icc a b) : T*s ≤ p₂ T x := by
      calc
        _ = (T*q^2)*exp (q*a) := by dsimp [s]; ring
        _ ≤ p₂ T x := mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hq.le)) (by positivity)
    have hc : ContinuousOn (p₂ T) (Icc a b) := by unfold p₂; fun_prop
    refine (oscillatory_second_derivative hab hm₀ (mul_pos hT hs) hA hA'c
      (fun x hx => by simpa only [Real.norm_eq_abs] using hM₀ x hx) (fun x _ => hp T t x)
      (fun x _ => hp₁ T t x) hc hcurv).trans ?_
    rw [sqrt_mul hT.le, mul_comm (sqrt T), ← div_div]
    exact div_le_div_of_nonneg_right (show N ≤ |N|+|H|+1 by linarith [le_abs_self N, abs_nonneg H])
      (sqrt_nonneg T)
  · intro T t hT ht
    have htn : 0 < |t| := (mul_pos hK hT).trans_le ht
    let D := |t|/2
    have hD : 0 < D := by dsimp [D]; positivity
    have hc : ContinuousOn (p₃ T) (Icc a b) := by unfold p₃; fun_prop
    have hi (x : ℝ) (hx : x ∈ Icc a b) : T*q*exp (q*x) ≤ D := by
      have h := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hq.le))
        (show 0 ≤ T*q by positivity)
      dsimp [K] at ht
      dsimp [D]
      nlinarith
    have hder (x : ℝ) (hx : x ∈ Icc a b) : D ≤ |p₁ T t x| ∧
        |p₂ T x| ≤ q*D ∧ |p₃ T x| ≤ q^2*D := by
      have htn' : |t| ≤ |p₁ T t x| + T*q*exp (q*x) := by
        calc
          _ = |p₁ T t x + -(T*q*exp (q*x))| := by congr 1; dsimp [p₁]; ring
          _ ≤ |p₁ T t x| + |-(T*q*exp (q*x))| := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_of_nonneg (show 0 ≤ T*q*exp (q*x) by positivity)]
      refine ⟨by dsimp [D] at *; linarith [hi x hx], ?_, ?_⟩
      · rw [abs_of_nonneg (by dsimp [p₂]; positivity)]
        convert mul_le_mul_of_nonneg_left (hi x hx) hq.le using 1
        dsimp [p₂]
        ring
      · rw [abs_of_nonneg (by dsimp [p₃]; positivity)]
        convert mul_le_mul_of_nonneg_left (hi x hx) (sq_nonneg q) using 1
        dsimp [p₃]
        ring
    have h := oscillatory_nonstationary_tail hab hD hm₀ hm₁ hm₂ hq.le (sq_nonneg q)
      hA hA' hA'' (fun x _ => hp T t x) (fun x _ => hp₁ T t x)
      (fun x _ => hp₂ T x) hc hzero
      (fun x hx => ⟨by simpa only [Real.norm_eq_abs] using hM₀ x hx,
        by simpa only [Real.norm_eq_abs] using hM₁ x hx,
        by simpa only [Real.norm_eq_abs] using hM₂ x hx, hder x hx⟩)
    have he : D^2 = t^2/4 := by dsimp [D]; rw [div_pow, sq_abs]; norm_num
    rw [he, div_div_eq_mul_div] at h
    exact h.trans (div_le_div_of_nonneg_right
      (show H ≤ |N|+|H|+1 by linarith [le_abs_self H, abs_nonneg N]) (sq_nonneg _))

theorem norm_oscillation_neg {a b : ℝ} {A p : ℝ → ℝ} :
    ‖∫ x in a..b, (A x : ℂ) * phaseUnit (-p x)‖ =
      ‖∫ x in a..b, (A x : ℂ) * phaseUnit (p x)‖ := by
  have hh (x : ℝ) : (A x : ℂ) * phaseUnit (-p x) = conj ((A x : ℂ) * phaseUnit (p x)) := by
    rw [map_mul, Complex.conj_ofReal]
    unfold phaseUnit
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      mul_neg, neg_mul]
  simp_rw [hh]
  rw [intervalIntegral.intervalIntegral_conj]
  exact Complex.norm_conj _

end Selberg
