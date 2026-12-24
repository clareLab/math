module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import SelbergOrthogonality.PowerRH.ArchGamma
public import SelbergOrthogonality.Factorization.AuxRH

@[expose] public section

noncomputable section

namespace B0072

open Complex
open scoped ComplexConjugate

theorem inv_sqrt_two_pos : 0 < (1 / √2 : ℝ) := by positivity

theorem five_div_eight_le_inv_sqrt_two : 5 / 8 ≤ (1 / √2 : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem inv_sqrt_two_le_one : (1 / √2 : ℝ) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

def gammaRatio (Q : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * (Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) ^ 128

theorem re_inv_sqrt_two_mul (s : ℂ) : (((1 / √2 : ℝ) : ℂ) * s).re = 1 / √2 * s.re :=
  re_ofReal_mul _ _

theorem re_inv_sqrt_two_mul_pos {s : ℂ} (hs : 0 < s.re) : 0 < (((1 / √2 : ℝ) : ℂ) * s).re := by
  rw [re_inv_sqrt_two_mul]
  exact mul_pos inv_sqrt_two_pos hs

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  simpa using (Selberg.PowerRH.gR_diff (c := 0) le_rfl hs).1

theorem differentiableAt_gamma_inv_sqrt_two_mul {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s)) s :=
  (Complex.differentiableAt_Gamma _ (Selberg.PowerRH.gam_ne (re_inv_sqrt_two_mul_pos hs))).comp s
    (differentiableAt_id.const_mul _)

theorem differentiableAt_gammaQuotient {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) s :=
  (differentiableAt_gamma_inv_sqrt_two_mul hs).div (differentiableAt_Gammaℝ hs)
    (Gammaℝ_ne_zero_of_re_pos hs)

theorem gammaQuotient_ne_zero {s : ℂ} (hs : 0 < s.re) :
    Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (re_inv_sqrt_two_mul_pos hs))
    (Gammaℝ_ne_zero_of_re_pos hs)

theorem cpow_ofReal_ne_zero {Q : ℝ} (hQ : 0 < Q) (s : ℂ) : (Q : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hQ.ne'))

theorem differentiableAt_gammaRatio {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (gammaRatio Q) s :=
  (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hQ.ne'))).mul
    ((differentiableAt_gammaQuotient hs).pow 128)

theorem gammaRatio_ne_zero {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) : gammaRatio Q s ≠ 0 :=
  mul_ne_zero (cpow_ofReal_ne_zero hQ s) (pow_ne_zero _ (gammaQuotient_ne_zero hs))

theorem conj_gammaRatio {Q : ℝ} (hQ : 0 < Q) (s : ℂ) :
    conj (gammaRatio Q (conj s)) = gammaRatio Q s := by
  have hc : (Q : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hQ.le]
    exact Real.pi_ne_zero.symm
  have e : ((1 / √2 : ℝ) : ℂ) * conj s = conj (((1 / √2 : ℝ) : ℂ) * s) := by simp
  unfold gammaRatio
  rw [map_mul, map_pow, map_div₀, cpow_conj _ _ hc, conj_conj, conj_ofReal, e, Complex.Gamma_conj,
    conj_conj, Gammaℝ_conj, conj_conj]

theorem logDeriv_cpow_ofReal {Q : ℝ} (hQ : 0 < Q) (s : ℂ) :
    logDeriv (fun s : ℂ => (Q : ℂ) ^ s) s = (Real.log Q : ℂ) := by
  have hc : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  rw [logDeriv_apply, ((hasDerivAt_id' (x := s)).const_cpow (.inl hc)).deriv,
    ofReal_log hQ.le]
  field_simp [cpow_ofReal_ne_zero hQ s]

theorem logDeriv_gamma_inv_sqrt_two_mul {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s)) s =
      ((1 / √2 : ℝ) : ℂ) * digamma (((1 / √2 : ℝ) : ℂ) * s) := by
  have hΓ := Complex.differentiableAt_Gamma _
    (Selberg.PowerRH.gam_ne (re_inv_sqrt_two_mul_pos hs))
  have hg : HasDerivAt (fun s : ℂ => ((1 / √2 : ℝ) : ℂ) * s) ((1 / √2 : ℝ) : ℂ) s := by
    simpa using (hasDerivAt_id s).const_mul (((1 / √2 : ℝ) : ℂ))
  rw [show (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s)) =
      Gamma ∘ fun s : ℂ => ((1 / √2 : ℝ) : ℂ) * s from rfl,
    logDeriv_comp hΓ hg.differentiableAt, hg.deriv, ← digamma_def]
  ring

theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -((Real.log Real.pi : ℝ) : ℂ) / 2 + digamma (s / 2) / 2 := by
  simpa using Selberg.PowerRH.gR_logDeriv (c := 0) le_rfl hs

theorem logDeriv_gammaRatio {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (gammaRatio Q) s = ((Real.log Q + 64 * Real.log Real.pi : ℝ) : ℂ) +
      ((128 * (1 / √2) : ℝ) : ℂ) * digamma (((1 / √2 : ℝ) : ℂ) * s) -
        ((64 : ℝ) : ℂ) * digamma (s / 2) := by
  have hc : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have h1 : logDeriv (gammaRatio Q) s = logDeriv (fun s : ℂ => (Q : ℂ) ^ s) s +
      logDeriv (fun s : ℂ => (Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) ^ 128) s :=
    logDeriv_fun_mul (f := fun s : ℂ => (Q : ℂ) ^ s)
      (g := fun s : ℂ => (Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) ^ 128) s
      (cpow_ofReal_ne_zero hQ s) (pow_ne_zero _ (gammaQuotient_ne_zero hs))
      (differentiableAt_id.const_cpow (.inl hc)) ((differentiableAt_gammaQuotient hs).pow 128)
  have h2 : logDeriv (fun s : ℂ => (Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) ^ 128) s =
      (128 : ℕ) * logDeriv (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) s :=
    logDeriv_fun_pow (differentiableAt_gammaQuotient hs) 128
  have h3 : logDeriv (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s) / Gammaℝ s) s =
      logDeriv (fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s)) s - logDeriv Gammaℝ s :=
    logDeriv_fun_div (f := fun s : ℂ => Gamma (((1 / √2 : ℝ) : ℂ) * s)) (g := Gammaℝ) s
      (Complex.Gamma_ne_zero_of_re_pos (re_inv_sqrt_two_mul_pos hs))
      (Gammaℝ_ne_zero_of_re_pos hs) (differentiableAt_gamma_inv_sqrt_two_mul hs)
      (differentiableAt_Gammaℝ hs)
  rw [h1, h2, h3, logDeriv_cpow_ofReal hQ, logDeriv_gamma_inv_sqrt_two_mul hs,
    logDeriv_Gammaℝ hs]
  push_cast
  ring

theorem re_digamma_le_log_norm_add {w : ℂ} (hw : 1 / 8 ≤ w.re) :
    (digamma w).re ≤ Real.log ‖w‖ + Selberg.PowerRH.Bd := by
  have h := Selberg.digamma_re_sub_log_le (x0 := 1 / 8) (by norm_num) hw
  have := (abs_le.1 h).2
  unfold Selberg.PowerRH.Bd
  linarith

theorem re_logDeriv_gammaRatio_ge :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∀ s : ℂ, 1 / 4 ≤ s.re →
      Real.log (L + |s.im|) + 15 * Real.log (2 + |s.im|) - C ≤
        (logDeriv (gammaRatio L) s).re := by
  have hB := Selberg.PowerRH.Bd_nonneg
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨128 + 64 * Real.log 16 + 192 * Selberg.PowerRH.Bd, by positivity, fun L hL s hs => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  rw [logDeriv_gammaRatio hL0 (by linarith)]
  simp only [sub_re, add_re, re_ofReal_mul, ofReal_re]
  set a : ℝ := 1 / √2 with ha
  have ha0 : 0 < a := inv_sqrt_two_pos
  have ha5 : 5 / 8 ≤ a := five_div_eight_le_inv_sqrt_two
  have ha1 : a ≤ 1 := inv_sqrt_two_le_one
  set y := Real.log (2 + |s.im|) with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  set n := Real.log ‖s‖ with hn
  have hw1 : 1 / 8 ≤ ((a : ℂ) * s).re := by rw [re_ofReal_mul]; nlinarith
  have hw2 : 1 / 8 ≤ (s / 2).re := by simp; linarith
  have h1 := Selberg.PowerRH.re_digamma_low hw1
  have h2 := re_digamma_le_log_norm_add hw2
  have e1 : Real.log ‖(a : ℂ) * s‖ = Real.log a + n := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ha0.le,
      Real.log_mul ha0.ne' (norm_ne_zero_iff.mpr hs0)]
  have e2 : Real.log ‖s / 2‖ = n - Real.log 2 := by
    rw [norm_div, Complex.norm_two, Real.log_div (norm_ne_zero_iff.mpr hs0) two_ne_zero]
  rw [e1] at h1
  rw [e2] at h2
  have hn1 : y - Real.log 16 ≤ n := by
    have h3 := Selberg.PowerRH.log_norm_low (a := 1 / 4) (by norm_num) hs
    have h4 : y - Real.log 16 ≤ Real.log ((1 / 4 + |s.im|) / 2) := by
      rw [hy, ← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
    linarith
  have hloga : -1 ≤ Real.log a := by
    have h5 := Real.one_sub_inv_le_log_of_pos ha0
    have h6 : a⁻¹ ≤ 2 := by
      rw [ha, one_div, inv_inv]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    linarith
  have hLt : Real.log (L + |s.im|) ≤ Real.log L + y := by
    rw [hy, ← Real.log_mul hL0.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
  have hπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have k1 : a * (Real.log a + n - Selberg.PowerRH.Bd) ≤ a * (digamma ((a : ℂ) * s)).re :=
    mul_le_mul_of_nonneg_left h1 ha0.le
  have k2 : (128 * a - 64) * (y - Real.log 16) ≤ (128 * a - 64) * n :=
    mul_le_mul_of_nonneg_left hn1 (by linarith)
  have k3 : -1 ≤ a * Real.log a := by nlinarith
  have k4 : 16 * y - 64 * Real.log 16 ≤ (128 * a - 64) * (y - Real.log 16) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha5) hy0, mul_nonneg (sub_nonneg.2 ha1) h16]
  have k5 : a * Selberg.PowerRH.Bd ≤ Selberg.PowerRH.Bd := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) hB]
  linarith

theorem quadraticGrowth_pow {f : ℂ → ℂ} (hf : Selberg.QuadraticGrowth f) (n : ℕ) :
    Selberg.QuadraticGrowth fun z => f z ^ n := by
  induction n with
  | zero => simpa using Selberg.qg_const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem quadraticGrowth_inv_Gammaℝ : Selberg.QuadraticGrowth fun z => (Gammaℝ z)⁻¹ := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have := (Selberg.qg_cpow hπ (1 / 2)).mul
    (Selberg.qg_affine Selberg.reciprocal_gamma_growth (1 / 2) 0)
  convert this using 2 with z
  rw [Gammaℝ_def, mul_inv, ← cpow_neg]
  ring_nf

theorem norm_gammaRatio_le {Q : ℝ} (hQ : 0 < Q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 8 ≤ w.re → ‖gammaRatio Q w‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2) := by
  have hq : Selberg.QuadraticGrowth fun z : ℂ => (Q : ℂ) ^ z := by
    simpa using Selberg.qg_cpow hQ 1
  obtain ⟨CA, hCA, hA⟩ := hq.mul (quadraticGrowth_pow quadraticGrowth_inv_Gammaℝ 128)
  refine ⟨CA + 1408, by positivity, fun w hw => ?_⟩
  have ha5 := five_div_eight_le_inv_sqrt_two
  have ha1 := inv_sqrt_two_le_one
  have hre : 15 / 64 ≤ (((1 / √2 : ℝ) : ℂ) * w).re := by
    rw [re_inv_sqrt_two_mul]; nlinarith
  have hG := Selberg.norm_gamma_le_exp (by norm_num : (0 : ℝ) < 15 / 64) hre
  have hn : ‖((1 / √2 : ℝ) : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg inv_sqrt_two_pos.le]
    nlinarith [norm_nonneg w]
  have hX : 0 ≤ ‖w‖ := norm_nonneg w
  have hG' : ‖Gamma (((1 / √2 : ℝ) : ℂ) * w)‖ ≤ Real.exp (11 * (1 + ‖w‖) ^ 2) := by
    refine hG.trans ?_
    have e1 : 2 / (15 / 64 : ℝ) ≤ Real.exp (128 / 15) := by
      have := Real.add_one_le_exp (128 / 15 : ℝ)
      norm_num at this ⊢
      linarith
    calc 2 / (15 / 64 : ℝ) * Real.exp (2 * ‖((1 / √2 : ℝ) : ℂ) * w‖ ^ 2)
        ≤ Real.exp (128 / 15) * Real.exp (2 * ‖w‖ ^ 2) := by
          gcongr
      _ = Real.exp (128 / 15 + 2 * ‖w‖ ^ 2) := by rw [← Real.exp_add]
      _ ≤ Real.exp (11 * (1 + ‖w‖) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have e : gammaRatio Q w = ((Q : ℂ) ^ w * ((Gammaℝ w)⁻¹) ^ 128) *
      Gamma (((1 / √2 : ℝ) : ℂ) * w) ^ 128 := by
    unfold gammaRatio
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [e, norm_mul, norm_pow]
  calc ‖(Q : ℂ) ^ w * ((Gammaℝ w)⁻¹) ^ 128‖ * ‖Gamma (((1 / √2 : ℝ) : ℂ) * w)‖ ^ 128
      ≤ Real.exp (CA * (1 + ‖w‖) ^ 2) * Real.exp (11 * (1 + ‖w‖) ^ 2) ^ 128 := by
        gcongr
        exact hA w
    _ = Real.exp ((CA + 1408) * (1 + ‖w‖) ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

end B0072
