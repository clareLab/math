module

public import SelbergDefinitions.TwistPrimitive.Completed
public import SelbergDefinitions.Statement.Basic
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

lemma gamma_arg_re_pos (A : Archimedean) (j : Fin A.r) {s : ℂ} (hs : 0 < s.re) :
    0 < ((A.weight j : ℂ) * s + A.shift j).re := by
  have : ((A.weight j : ℂ) * s + A.shift j).re = A.weight j * s.re + (A.shift j).re := by simp
  rw [this]
  exact add_pos_of_pos_of_nonneg (mul_pos (A.hw j) hs) (A.hs j)

lemma factor_differentiableAt (A : Archimedean) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ A.factor s := by
  unfold Archimedean.factor
  refine DifferentiableAt.mul ?_ (DifferentiableAt.fun_finsetProd fun j _ => ?_)
  · exact differentiableAt_id.const_cpow (.inl (by exact_mod_cast A.hQ.ne'))
  · refine (Complex.differentiableAt_Gamma _ fun n hn => ?_).comp s (by fun_prop)
    have h := gamma_arg_re_pos A j hs
    rw [hn] at h
    simp at h
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma factor_ne_zero (A : Archimedean) {s : ℂ} (hs : 0 < s.re) : A.factor s ≠ 0 := by
  unfold Archimedean.factor
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ =>
    Complex.Gamma_ne_zero_of_re_pos (gamma_arg_re_pos A j hs))
  exact Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast A.hQ.ne'))

lemma reflect_differentiableAt {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f (1 - conj s)) :
    DifferentiableAt ℂ (fun z => conj (f (1 - conj z))) s := by
  have h1 : DifferentiableAt ℂ (fun w => f (1 - w)) (conj s) :=
    hf.comp (conj s) (by fun_prop)
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  exact h2

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

lemma xiR_differentiableAt (hC : Continuation a A m g) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (xiR A m g) s :=
  ((differentiableAt_id.pow m).mul (factor_differentiableAt A hs)).mul
    (hC.entire s)

lemma xiR_equation (hC : Continuation a A m g) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    xiR A m g s = A.root * conj (xiR A m g (1 - conj s)) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at h1; simp at h1
  have key := hC.equation s h0 h1
  have e1 : xiR A m g s = (s * (s - 1)) ^ m * (A.factor s * (g s / (s - 1) ^ m)) := by
    unfold xiR
    rw [mul_pow]
    field_simp
  have e2 : conj (xiR A m g (1 - conj s)) = (s * (s - 1)) ^ m *
      conj (A.factor (1 - conj s) * (g (1 - conj s) / ((1 - conj s) - 1) ^ m)) := by
    have hc : (1 - conj s) - 1 ≠ 0 := by
      simp only [sub_sub_cancel_left, neg_ne_zero]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    unfold xiR
    have e3 : (1 - conj s) ^ m * A.factor (1 - conj s) * g (1 - conj s) =
        ((1 - conj s) * ((1 - conj s) - 1)) ^ m *
          (A.factor (1 - conj s) * (g (1 - conj s) / ((1 - conj s) - 1) ^ m)) := by
      rw [mul_pow]
      field_simp
    rw [e3, map_mul, map_pow]
    congr 2
    simp only [map_mul, map_sub, map_one, conj_conj]
    ring
  rw [e1, key, e2]
  ring

lemma xi_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) : xi A m g s = xiR A m g s := by
  simp [xi, hs]

lemma xi_eq_of_re_lt_one (hC : Continuation a A m g) {s : ℂ} (hs : s.re < 1) :
    xi A m g s = A.root * conj (xiR A m g (1 - conj s)) := by
  by_cases h0 : 0 < s.re
  · rw [xi_eq_of_re_pos h0, xiR_equation hC h0 hs]
  · simp [xi, h0]

lemma xi_differentiable (hC : Continuation a A m g) : Differentiable ℂ (xi A m g) := by
  intro s
  by_cases h0 : 0 < s.re
  · have hev : xi A m g =ᶠ[𝓝 s] xiR A m g := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0] with z hz
      exact xi_eq_of_re_pos hz
    exact (xiR_differentiableAt hC h0).congr_of_eventuallyEq hev
  · push Not at h0
    have h1 : s.re < 1 := by linarith
    have hev : xi A m g =ᶠ[𝓝 s] fun z => A.root * conj (xiR A m g (1 - conj z)) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h1] with z hz
      exact xi_eq_of_re_lt_one hC hz
    refine (DifferentiableAt.const_mul ?_ _).congr_of_eventuallyEq hev
    refine reflect_differentiableAt (xiR_differentiableAt hC ?_)
    simp
    linarith

lemma xi_equation (hC : Continuation a A m g) (s : ℂ) :
    xi A m g s = A.root * conj (xi A m g (1 - conj s)) := by
  by_cases h1 : s.re < 1
  · rw [xi_eq_of_re_lt_one hC h1, xi_eq_of_re_pos (by simp; linarith)]
  · push Not at h1
    rw [xi_eq_of_re_pos (by linarith), xi_eq_of_re_lt_one hC (by simp; linarith)]
    simp only [map_mul, conj_conj]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, A.hr]
    simp

lemma lseries_eq (hC : Continuation a A m g) {s : ℂ} (hs : 1 < s.re) :
    LSeries a s = g s / (s - 1) ^ m :=
  (hC.series s hs).LSeries_eq

lemma g_ne_zero (hC : Continuation a A m g) (hE : GlobalEuler a) {s : ℂ} (hs : 1 < s.re) :
    g s ≠ 0 := by
  obtain ⟨θ, C, b, -, -, -, hb⟩ := hE
  have hL := (hb s hs).2
  have hs1 : s - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
  intro hg
  have := lseries_eq hC hs
  rw [hg, zero_div, hL] at this
  exact Complex.exp_ne_zero _ this

lemma xi_ne_zero_of_one_lt (hC : Continuation a A m g) (hE : GlobalEuler a) {s : ℂ}
    (hs : 1 < s.re) : xi A m g s ≠ 0 := by
  rw [xi_eq_of_re_pos (by linarith)]
  unfold xiR
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) (factor_ne_zero A (by linarith)))
    (g_ne_zero hC hE hs)

lemma xi_ne_zero_of_neg (hC : Continuation a A m g) (hE : GlobalEuler a) {s : ℂ}
    (hs : s.re < 0) : xi A m g s ≠ 0 := by
  rw [xi_equation hC]
  refine mul_ne_zero (by rw [← norm_ne_zero_iff, A.hr]; exact one_ne_zero) ?_
  rw [map_ne_zero]
  exact xi_ne_zero_of_one_lt hC hE (by simp; linarith)

lemma xi_zero_re (hC : Continuation a A m g) (hE : GlobalEuler a) {s : ℂ}
    (hs : xi A m g s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  constructor
  · by_contra h; push Not at h; exact xi_ne_zero_of_neg hC hE h hs
  · by_contra h; push Not at h; exact xi_ne_zero_of_one_lt hC hE h hs

end Selberg.Explicit
