module

public import SelbergOrthogonality.TwistPrimitive.FactorData
public import SelbergOrthogonality.TwistPrimitive.TestFamily
public import SelbergOrthogonality.TwistPrimitive.Window

@[expose] public section

noncomputable section

open Complex Complex.Hadamard MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

def _root_.Selberg.Archimedean.normal (A : Archimedean) : Archimedean :=
  { A with Q := 1, hQ := one_pos, root := 1, hr := norm_one }

def modH (T : ℕ) (x : ℝ) (ξ : ℝ) : ℂ := famH T ξ * cexp (-(x : ℂ) * ξ * I)

lemma modH_bump (T : ℕ) (x : ℝ) : Bump (modH T x) := by
  have hb := famH_bump T
  have hexp : ContDiff ℝ ⊤ (fun ξ : ℝ => cexp (-(x : ℂ) * ξ * I)) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  exact ⟨hb.smooth.mul (hexp.of_le le_top), hb.supp.mul_right⟩

lemma modH_zero_of_log (T : ℕ) (x : ℝ) {ξ : ℝ} (h : Real.log 2 ≤ |ξ|) : modH T x ξ = 0 := by
  rw [modH, famH_zero_of_log T h, zero_mul]

lemma lap_modH_line {T : ℕ} (hT : 0 < T) (x t : ℝ) :
    lap (modH T x) ((1 / 2 : ℝ) + t * I) = (famR T (t - x) : ℂ) := by
  have e : modH T x = fun ξ => famH T ξ * cexp (-(x : ℂ) * ξ * I) := rfl
  rw [e, lap_mod]
  rw [show ((1 / 2 : ℝ) : ℂ) + t * I - x * I = ((1 / 2 : ℝ) : ℂ) + ((t - x : ℝ) : ℂ) * I by
    push_cast; ring]
  exact lap_famH_line hT (t - x)

lemma integral_famR (T : ℕ) : ∫ t, famR T t = 0 := by
  have h := integral_neg_eq_self (fun t => famR T t) volume
  simp only [famR_neg, integral_neg] at h
  linarith

lemma integral_famR_shift (T : ℕ) (x : ℝ) : ∫ t, famR T (t - x) = 0 := by
  rw [integral_sub_right_eq_self (fun t => famR T t) x]
  exact integral_famR T

def momentB (D : Archimedean × ℕ × ℕ × ℕ) (T : ℕ) (x : ℝ) : ℂ :=
  (∫ t : ℝ, lap (modH T x) ((1 / 2 : ℝ) + t * I) *
      ((2 * (logDeriv D.1.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) / (2 * Real.pi) -
    (D.2.2.1 : ℂ) * lap (modH T x) 0 + (D.2.1 : ℂ) * (lap (modH T x) 0 + lap (modH T x) 1) -
    (D.2.2.2 : ℂ) * lap (modH T x) 1

lemma re_logDeriv_line (A : Archimedean) (t : ℝ) :
    (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re =
      Real.log A.Q + (logDeriv A.normal.factor ((1 / 2 : ℝ) + t * I)).re := by
  have hs : (0 : ℝ) < (((1 / 2 : ℝ) : ℂ) + t * I).re := by simp
  rw [logDeriv_factor A hs, logDeriv_factor A.normal hs]
  simp [Archimedean.normal]
  rfl

lemma integral_line_normal {T : ℕ} (hT : 0 < T) (x : ℝ) (A : Archimedean) :
    (∫ t : ℝ, lap (modH T x) ((1 / 2 : ℝ) + t * I) *
        ((2 * (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) =
      ∫ t : ℝ, lap (modH T x) ((1 / 2 : ℝ) + t * I) *
        ((2 * (logDeriv A.normal.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ) := by
  have hb := modH_bump T x
  obtain ⟨K, hK0, hK⟩ := logDeriv_factor_bound A.normal
  have hu : Continuous fun t : ℝ =>
      (((2 * (logDeriv A.normal.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (Complex.continuous_re.comp (gl_continuous A.normal (by norm_num))))
  have h1 := integrable_lap_mul hb (1 / 2) hu (N := 1) (K := 2 * (3 * K)) fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    have := (Complex.abs_re_le_norm _).trans
      (norm_gl_line A.normal hK0 hK (c := 1 / 2) (by norm_num) (by norm_num) t)
    nlinarith
  have h2 := integrable_lap_mul hb (1 / 2) (u := fun _ => ((2 * Real.log A.Q : ℝ) : ℂ))
    continuous_const (N := 0) (K := ‖((2 * Real.log A.Q : ℝ) : ℂ)‖) fun t => by simp
  have e : (fun t : ℝ => lap (modH T x) ((1 / 2 : ℝ) + t * I) *
      ((2 * (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) =
      fun t : ℝ => lap (modH T x) ((1 / 2 : ℝ) + t * I) *
        ((2 * (logDeriv A.normal.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ) +
        lap (modH T x) ((1 / 2 : ℝ) + t * I) * ((2 * Real.log A.Q : ℝ) : ℂ) := by
    funext t
    rw [re_logDeriv_line]
    push_cast
    ring
  rw [e, integral_add h1 h2]
  have h3 : (∫ t : ℝ, lap (modH T x) ((1 / 2 : ℝ) + t * I) * ((2 * Real.log A.Q : ℝ) : ℂ)) = 0 := by
    simp_rw [lap_modH_line hT]
    rw [integral_mul_const, integral_complex_ofReal, integral_famR_shift, Complex.ofReal_zero,
      zero_mul]
  rw [h3, add_zero]

variable {b : Coeff} {Ab : Archimedean} {mb : ℕ} {gb : ℂ → ℂ}

theorem moment_all (hb : Continuation b Ab mb gb) (hE : GlobalEuler b) {T : ℕ} (hT : 0 < T)
    (x : ℝ) :
    HasSum (fun z : ℂ => if z = 0 ∨ z = 1 then 0 else
        (analyticOrderNatAt (xi Ab mb gb) z : ℂ) * lap (modH T x) z)
      (momentB (Ab.normal, mb, analyticOrderNatAt (xi Ab mb gb) 0,
        analyticOrderNatAt (xi Ab mb gb) 1) T x) := by
  classical
  obtain ⟨θ, Cb, bl, -, -, -, hrep⟩ := id hE
  obtain ⟨-, hs, heq⟩ := explicit_formula hb hE hrep (modH_bump T x)
  rw [prime_sum_zero (H := modH T x) (fun ξ hξ => modH_zero_of_log T x hξ) bl, mul_zero,
    sub_zero, integral_line_normal hT x Ab] at heq
  have hd := tsum_divisor (xi_differentiable hb) hs
  have h1 := hd.update 1 0
  have e : Function.update (fun z : ℂ => if z = 0 then 0 else
      (analyticOrderNatAt (xi Ab mb gb) z : ℂ) * lap (modH T x) z) 1 0 =
      fun z : ℂ => if z = 0 ∨ z = 1 then 0 else
        (analyticOrderNatAt (xi Ab mb gb) z : ℂ) * lap (modH T x) z := by
    funext z
    by_cases hz1 : z = 1
    · simp [hz1]
    rw [Function.update_of_ne hz1]
    simp [hz1]
  rw [e] at h1
  convert h1 using 1
  simp only [one_ne_zero, ↓reduceIte, zero_sub, momentB]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [← heq]
  field_simp
  ring

end Selberg.Explicit
