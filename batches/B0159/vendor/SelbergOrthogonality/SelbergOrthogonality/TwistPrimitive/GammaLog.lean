module

public import SelbergOrthogonality.TwistPrimitive.Completed
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

lemma gamma_arg_ne (A : Archimedean) (j : Fin A.r) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (A.weight j : ℂ) * s + A.shift j ≠ -n := by
  intro hn
  have h := gamma_arg_re_pos A j hs
  rw [hn] at h
  simp at h
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma logDeriv_factor (A : Archimedean) {s : ℂ} (hs : 0 < s.re) :
    logDeriv A.factor s = (Real.log A.Q : ℂ) +
      ∑ j, (A.weight j : ℂ) * Complex.digamma (A.weight j * s + A.shift j) := by
  have hQ : (A.Q : ℂ) ≠ 0 := by exact_mod_cast A.hQ.ne'
  have e : A.factor = (fun s : ℂ => (A.Q : ℂ) ^ s) *
      fun s : ℂ => ∏ j, Complex.Gamma (A.weight j * s + A.shift j) := by
    funext s; rfl
  have hd : ∀ j, DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (A.weight j * s + A.shift j)) s :=
    fun j => (Complex.differentiableAt_Gamma _ (gamma_arg_ne A j hs)).comp s (by fun_prop)
  rw [e, logDeriv_mul (f := fun s : ℂ => (A.Q : ℂ) ^ s)
    (g := fun s : ℂ => ∏ j, Complex.Gamma (A.weight j * s + A.shift j)) s
    (Complex.cpow_ne_zero_iff.mpr (.inl hQ))
    (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Complex.Gamma_ne_zero_of_re_pos (gamma_arg_re_pos A j hs))
    (differentiableAt_id.const_cpow (.inl hQ)) (DifferentiableAt.fun_finsetProd fun j _ => hd j)]
  congr 1
  · rw [logDeriv_apply, (hasStrictDerivAt_const_cpow (x := (A.Q : ℂ)) (y := s) (.inl hQ)).hasDerivAt.deriv,
      ← Complex.ofReal_log A.hQ.le]
    field_simp [Complex.cpow_ne_zero_iff.mpr (.inl hQ)]
  · rw [logDeriv_fun_prod (f := fun j (s : ℂ) => Complex.Gamma (A.weight j * s + A.shift j))
      (fun j _ => Complex.Gamma_ne_zero_of_re_pos (gamma_arg_re_pos A j hs))
      (fun j _ => hd j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (fun s : ℂ => Complex.Gamma (A.weight j * s + A.shift j)) =
        Complex.Gamma ∘ fun s => (A.weight j : ℂ) * s + A.shift j := rfl
    rw [hc, logDeriv_comp (g := fun s : ℂ => (A.weight j : ℂ) * s + A.shift j) (x := s)
      (Complex.differentiableAt_Gamma _ (gamma_arg_ne A j hs)) (by fun_prop)]
    have hd' : deriv (fun s : ℂ => (A.weight j : ℂ) * s + A.shift j) s = A.weight j := by
      simp
    rw [hd', Complex.digamma, mul_comm]

lemma logDeriv_factor_differentiableOn (A : Archimedean) :
    DifferentiableOn ℂ (logDeriv A.factor) {s | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ A.factor {s | 0 < s.re} := fun s hs =>
    (factor_differentiableAt A hs).differentiableWithinAt
  intro s hs
  exact ((hd.deriv hU) s hs).div (hd s hs) (factor_ne_zero A hs)

lemma logDeriv_factor_bound (A : Archimedean) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv A.factor s‖ ≤ K * (1 + ‖s‖) := by
  have hex := fun j => Complex.exists_norm_digamma_le_log (a := A.weight j / 2)
    (b := 2 * A.weight j + (A.shift j).re) (by linarith [A.hw j])
  choose C hC0 hC using hex
  refine ⟨|Real.log A.Q| + ∑ j, A.weight j * C j * (A.weight j + ‖A.shift j‖ + 1),
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => by
      have := A.hw j; have := hC0 j; positivity), fun s h1 h2 => ?_⟩
  have hs1 : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  have hj : ∀ j, ‖(A.weight j : ℂ) * Complex.digamma (A.weight j * s + A.shift j)‖ ≤
      A.weight j * C j * (A.weight j + ‖A.shift j‖ + 1) * (1 + ‖s‖) := by
    intro j
    set z := (A.weight j : ℂ) * s + A.shift j with hz
    have hw := A.hw j
    have hc := hC0 j
    have hzre : z.re = A.weight j * s.re + (A.shift j).re := by simp [z]
    have hzim : z.im = A.weight j * s.im + (A.shift j).im := by simp [z]
    have hμ := A.hs j
    have hb1 := hC j z (by rw [hzre]; nlinarith) (by rw [hzre]; nlinarith)
    have him : |z.im| ≤ A.weight j * ‖s‖ + ‖A.shift j‖ := by
      rw [hzim]
      calc |A.weight j * s.im + (A.shift j).im| ≤ |A.weight j * s.im| + |(A.shift j).im| :=
            abs_add_le _ _
        _ ≤ A.weight j * ‖s‖ + ‖A.shift j‖ := by
          rw [abs_mul, abs_of_pos hw]
          gcongr
          · exact Complex.abs_im_le_norm s
          · exact Complex.abs_im_le_norm _
    have hlog : Real.log (|z.im| + 2) ≤ |z.im| + 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < |z.im| + 2 by positivity)
      linarith
    have hX : A.weight j * ‖s‖ + ‖A.shift j‖ + 1 ≤ (A.weight j + ‖A.shift j‖ + 1) * (1 + ‖s‖) := by
      nlinarith [norm_nonneg s, norm_nonneg (A.shift j)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    calc A.weight j * ‖Complex.digamma z‖
        ≤ A.weight j * (C j * (A.weight j * ‖s‖ + ‖A.shift j‖ + 1)) := by
          gcongr
          calc ‖Complex.digamma z‖ ≤ C j * Real.log (|z.im| + 2) := hb1
            _ ≤ C j * (|z.im| + 1) := by gcongr
            _ ≤ C j * (A.weight j * ‖s‖ + ‖A.shift j‖ + 1) := by gcongr
      _ ≤ A.weight j * (C j * ((A.weight j + ‖A.shift j‖ + 1) * (1 + ‖s‖))) := by gcongr
      _ = A.weight j * C j * (A.weight j + ‖A.shift j‖ + 1) * (1 + ‖s‖) := by ring
  rw [logDeriv_factor A (by linarith)]
  calc ‖(Real.log A.Q : ℂ) + ∑ j, (A.weight j : ℂ) * Complex.digamma (A.weight j * s + A.shift j)‖
      ≤ ‖(Real.log A.Q : ℂ)‖ +
          ‖∑ j, (A.weight j : ℂ) * Complex.digamma (A.weight j * s + A.shift j)‖ :=
        norm_add_le _ _
    _ ≤ |Real.log A.Q| * (1 + ‖s‖) +
          ∑ j, A.weight j * C j * (A.weight j + ‖A.shift j‖ + 1) * (1 + ‖s‖) := by
        gcongr
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact le_mul_of_one_le_right (abs_nonneg _) hs1
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ = _ := by rw [← Finset.sum_mul]; ring

end Selberg.Explicit
