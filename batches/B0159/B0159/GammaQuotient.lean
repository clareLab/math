module

public import B0072.GammaRatio
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

namespace B0159

open Complex
open scoped ComplexConjugate

def gammaQuotient (n : ℕ) (lam Q : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n / Gammaℝ s ^ 2

variable {n : ℕ} {lam Q : ℝ}

theorem re_ofReal_mul_pos (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) : 0 < ((lam : ℂ) * s).re := by
  rw [re_ofReal_mul]
  exact mul_pos hlam hs

theorem differentiableAt_gamma_ofReal_mul (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gamma ((lam : ℂ) * s)) s :=
  (Complex.differentiableAt_Gamma _ (Selberg.PowerRH.gam_ne (re_ofReal_mul_pos hlam hs))).comp s
    (differentiableAt_id.const_mul _)

theorem gamma_ofReal_mul_ne_zero (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    Gamma ((lam : ℂ) * s) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (re_ofReal_mul_pos hlam hs)

theorem differentiableAt_gammaQuotient (hQ : 0 < Q) (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (gammaQuotient n lam Q) s :=
  ((differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hQ.ne'))).mul
    ((differentiableAt_gamma_ofReal_mul hlam hs).pow n)).div
      ((B0072.differentiableAt_Gammaℝ hs).pow 2) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))

theorem gammaQuotient_ne_zero (hQ : 0 < Q) (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    gammaQuotient n lam Q s ≠ 0 :=
  div_ne_zero (mul_ne_zero (B0072.cpow_ofReal_ne_zero hQ s)
    (pow_ne_zero _ (gamma_ofReal_mul_ne_zero hlam hs)))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))

theorem conj_gammaQuotient (hQ : 0 < Q) (s : ℂ) :
    conj (gammaQuotient n lam Q (conj s)) = gammaQuotient n lam Q s := by
  have hc : (Q : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hQ.le]
    exact Real.pi_ne_zero.symm
  have e : (lam : ℂ) * conj s = conj ((lam : ℂ) * s) := by simp
  unfold gammaQuotient
  rw [map_div₀, map_mul, map_pow, map_pow, cpow_conj _ _ hc, conj_conj, conj_ofReal, e,
    Complex.Gamma_conj, conj_conj, Gammaℝ_conj, conj_conj]

theorem logDeriv_gamma_ofReal_mul (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => Gamma ((lam : ℂ) * s)) s = (lam : ℂ) * digamma ((lam : ℂ) * s) := by
  have hΓ := Complex.differentiableAt_Gamma _
    (Selberg.PowerRH.gam_ne (re_ofReal_mul_pos hlam hs))
  have hg : HasDerivAt (fun s : ℂ => (lam : ℂ) * s) (lam : ℂ) s := by
    simpa using (hasDerivAt_id s).const_mul (lam : ℂ)
  rw [show (fun s : ℂ => Gamma ((lam : ℂ) * s)) = Gamma ∘ fun s : ℂ => (lam : ℂ) * s from rfl,
    logDeriv_comp hΓ hg.differentiableAt, hg.deriv, ← digamma_def]
  ring

theorem logDeriv_gammaQuotient (hQ : 0 < Q) (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (gammaQuotient n lam Q) s = ((Real.log Q + Real.log Real.pi : ℝ) : ℂ) +
      ((n * lam : ℝ) : ℂ) * digamma ((lam : ℂ) * s) - digamma (s / 2) := by
  have hc : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have hN : DifferentiableAt ℂ (fun s : ℂ => (Q : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n) s :=
    (differentiableAt_id.const_cpow (.inl hc)).mul
      ((differentiableAt_gamma_ofReal_mul hlam hs).pow n)
  have h1 : logDeriv (gammaQuotient n lam Q) s =
      logDeriv (fun s : ℂ => (Q : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n) s -
        logDeriv (fun s : ℂ => Gammaℝ s ^ 2) s :=
    logDeriv_fun_div (f := fun s : ℂ => (Q : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n)
      (g := fun s : ℂ => Gammaℝ s ^ 2) s
      (mul_ne_zero (B0072.cpow_ofReal_ne_zero hQ s)
        (pow_ne_zero _ (gamma_ofReal_mul_ne_zero hlam hs)))
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)) hN ((B0072.differentiableAt_Gammaℝ hs).pow 2)
  have h2 : logDeriv (fun s : ℂ => (Q : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n) s =
      logDeriv (fun s : ℂ => (Q : ℂ) ^ s) s +
        logDeriv (fun s : ℂ => Gamma ((lam : ℂ) * s) ^ n) s :=
    logDeriv_fun_mul (f := fun s : ℂ => (Q : ℂ) ^ s)
      (g := fun s : ℂ => Gamma ((lam : ℂ) * s) ^ n) s (B0072.cpow_ofReal_ne_zero hQ s)
      (pow_ne_zero _ (gamma_ofReal_mul_ne_zero hlam hs))
      (differentiableAt_id.const_cpow (.inl hc)) ((differentiableAt_gamma_ofReal_mul hlam hs).pow n)
  rw [h1, h2, logDeriv_fun_pow (differentiableAt_gamma_ofReal_mul hlam hs) n,
    logDeriv_fun_pow (B0072.differentiableAt_Gammaℝ hs) 2, B0072.logDeriv_cpow_ofReal hQ,
    logDeriv_gamma_ofReal_mul hlam hs, B0072.logDeriv_Gammaℝ hs]
  push_cast
  ring

def digammaBound (x : ℝ) : ℝ := ∑' k : ℕ, ((x + k) ^ 2)⁻¹

theorem digammaBound_nonneg (x : ℝ) : 0 ≤ digammaBound x := tsum_nonneg fun k => by positivity

def stripConstant (n : ℕ) (lam : ℝ) : ℝ :=
  |n * lam - 1| * Real.log 12 + |n * lam * Real.log lam + Real.log (2 * Real.pi)| +
    n * lam * digammaBound (lam / 4) + digammaBound (1 / 8)

theorem stripConstant_nonneg (hlam : 0 < lam) : 0 ≤ stripConstant n lam := by
  have := digammaBound_nonneg (lam / 4)
  have := digammaBound_nonneg (1 / 8)
  have : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  unfold stripConstant
  positivity

theorem abs_log_norm_sub_log_le {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    |Real.log ‖s‖ - Real.log (2 + |s.im|)| ≤ Real.log 12 := by
  have hre := Complex.abs_re_le_norm s
  have him := Complex.abs_im_le_norm s
  have hn := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos (by linarith : (0 : ℝ) < s.re)] at hre hn
  have ht := abs_nonneg s.im
  have hlow : (2 + |s.im|) / 12 ≤ ‖s‖ := by
    rcases le_or_gt |s.im| (1 / 4) with h | h <;> linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hup : Real.log ‖s‖ ≤ Real.log (2 + |s.im|) := Real.log_le_log hs0 (by linarith)
  have hlo : Real.log (2 + |s.im|) - Real.log 12 ≤ Real.log ‖s‖ := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) hlow
  rw [abs_le]
  constructor <;> linarith

theorem abs_re_logDeriv_gammaQuotient_sub_le (hQ : 0 < Q) (hlam : 0 < lam) {s : ℂ}
    (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    |(logDeriv (gammaQuotient n lam Q) s).re - Real.log Q -
        (n * lam - 1) * Real.log (2 + |s.im|)| ≤ stripConstant n lam := by
  have hs0 : 0 < s.re := by linarith
  have hs : s ≠ 0 := fun h => by rw [h, zero_re] at hs0; exact lt_irrefl _ hs0
  rw [logDeriv_gammaQuotient hQ hlam hs0]
  simp only [sub_re, add_re, re_ofReal_mul, ofReal_re]
  have hw1 : lam / 4 ≤ ((lam : ℂ) * s).re := by rw [re_ofReal_mul]; nlinarith
  have hw2 : 1 / 8 ≤ (s / 2).re := by simp; linarith
  have e1 := Selberg.digamma_re_sub_log_le (by positivity : 0 < lam / 4) hw1
  have e2 := Selberg.digamma_re_sub_log_le (by norm_num : (0 : ℝ) < 1 / 8) hw2
  change |_| ≤ digammaBound (lam / 4) at e1
  change |_| ≤ digammaBound (1 / 8) at e2
  have n1 : Real.log ‖(lam : ℂ) * s‖ = Real.log lam + Real.log ‖s‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hlam.le,
      Real.log_mul hlam.ne' (norm_ne_zero_iff.mpr hs)]
  have n2 : Real.log ‖s / 2‖ = Real.log ‖s‖ - Real.log 2 := by
    rw [norm_div, Complex.norm_two, Real.log_div (norm_ne_zero_iff.mpr hs) two_ne_zero]
  rw [n1] at e1
  rw [n2] at e2
  have e3 := abs_log_norm_sub_log_le h1 h2
  have hpi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  have hna : 0 ≤ n * lam := by positivity
  set E1 := (digamma ((lam : ℂ) * s)).re - (Real.log lam + Real.log ‖s‖)
  set E2 := (digamma (s / 2)).re - (Real.log ‖s‖ - Real.log 2)
  set E3 := Real.log ‖s‖ - Real.log (2 + |s.im|)
  have key : Real.log Q + Real.log Real.pi + n * lam * (digamma ((lam : ℂ) * s)).re -
      (digamma (s / 2)).re - Real.log Q - (n * lam - 1) * Real.log (2 + |s.im|) =
      (n * lam - 1) * E3 + (n * lam * Real.log lam + Real.log (2 * Real.pi)) + n * lam * E1 -
        E2 := by
    rw [hpi]
    simp only [E1, E2, E3]
    ring
  rw [key]
  have k1 : |(n * lam - 1) * E3| ≤ |n * lam - 1| * Real.log 12 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have k2 : |n * lam * E1| ≤ n * lam * digammaBound (lam / 4) := by
    rw [abs_mul, abs_of_nonneg hna]
    exact mul_le_mul_of_nonneg_left e1 hna
  calc _ ≤ |(n * lam - 1) * E3| + |n * lam * Real.log lam + Real.log (2 * Real.pi)| +
        |n * lam * E1| + |E2| := by
        have := abs_add_le ((n * lam - 1) * E3 + (n * lam * Real.log lam +
          Real.log (2 * Real.pi)) + n * lam * E1) (-E2)
        have := abs_add_le ((n * lam - 1) * E3 + (n * lam * Real.log lam +
          Real.log (2 * Real.pi))) (n * lam * E1)
        have := abs_add_le ((n * lam - 1) * E3) (n * lam * Real.log lam + Real.log (2 * Real.pi))
        rw [abs_neg] at *
        rw [sub_eq_add_neg]
        linarith
    _ ≤ stripConstant n lam := by unfold stripConstant; linarith

theorem re_logDeriv_gammaQuotient_ge (hlam : 0 < lam) (L : ℕ) (hL : 1 ≤ L) {s : ℂ}
    (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    Real.log (L + |s.im|) + (n * lam - 2) * Real.log (2 + |s.im|) - stripConstant n lam ≤
      (logDeriv (gammaQuotient n lam L) s).re := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h := (abs_le.1 (abs_re_logDeriv_gammaQuotient_sub_le (n := n) hL0 hlam h1 h2)).1
  have hLt : Real.log (L + |s.im|) ≤ Real.log L + Real.log (2 + |s.im|) := by
    rw [← Real.log_mul hL0.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
  linarith

theorem re_logDeriv_gammaQuotient_line (hQ : 1 ≤ Q) (hlam : 0 < lam) (t : ℝ) :
    |(logDeriv (gammaQuotient n lam Q) (1 / 2 + (t : ℂ) * I)).re -
        (n * lam - 1) * Real.log (2 + |t|)| ≤ Real.log Q + stripConstant n lam := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
  have h := abs_re_logDeriv_gammaQuotient_sub_le (n := n) (by linarith : 0 < Q) hlam
    (s := 1 / 2 + (t : ℂ) * I) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him] at h
  have hl : 0 ≤ Real.log Q := Real.log_nonneg hQ
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem norm_gamma_ofReal_mul_le (hlam : 0 < lam) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 8 ≤ w.re →
      ‖Gamma ((lam : ℂ) * w)‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2) := by
  set c : ℝ := 3 * lam / 8 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨|Real.log (2 / c)| + 2 * lam ^ 2, by positivity, fun w hw => ?_⟩
  have hre : c ≤ ((lam : ℂ) * w).re := by rw [re_ofReal_mul, hc]; nlinarith
  have hG := Selberg.norm_gamma_le_exp hc0 hre
  have hn : ‖(lam : ℂ) * w‖ = lam * ‖w‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hlam.le]
  rw [hn] at hG
  have hX : 0 ≤ ‖w‖ := norm_nonneg w
  refine hG.trans ?_
  have e1 : 2 / c * Real.exp (2 * (lam * ‖w‖) ^ 2) =
      Real.exp (Real.log (2 / c) + 2 * (lam * ‖w‖) ^ 2) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  rw [e1]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Real.log (2 / c) ≤ |Real.log (2 / c)| * (1 + ‖w‖) ^ 2 := by
    have := le_abs_self (Real.log (2 / c))
    have : 1 ≤ (1 + ‖w‖) ^ 2 := by nlinarith
    nlinarith [abs_nonneg (Real.log (2 / c))]
  have h2 : 2 * (lam * ‖w‖) ^ 2 ≤ 2 * lam ^ 2 * (1 + ‖w‖) ^ 2 := by
    have : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith
    nlinarith [sq_nonneg lam]
  have e2 : (|Real.log (2 / c)| + 2 * lam ^ 2) * (1 + ‖w‖) ^ 2 =
      |Real.log (2 / c)| * (1 + ‖w‖) ^ 2 + 2 * lam ^ 2 * (1 + ‖w‖) ^ 2 := by ring
  rw [e2]
  linarith

theorem norm_gammaQuotient_le (hQ : 0 < Q) (hlam : 0 < lam) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 8 ≤ w.re →
      ‖gammaQuotient n lam Q w‖ ≤ Real.exp (M * (1 + ‖w‖) ^ 2) := by
  have hq : Selberg.QuadraticGrowth fun z : ℂ => (Q : ℂ) ^ z := by
    simpa using Selberg.qg_cpow hQ 1
  obtain ⟨CA, hCA, hA⟩ := hq.mul (B0072.quadraticGrowth_pow B0072.quadraticGrowth_inv_Gammaℝ 2)
  obtain ⟨M, hM, hG⟩ := norm_gamma_ofReal_mul_le hlam
  refine ⟨CA + n * M, by positivity, fun w hw => ?_⟩
  have e : gammaQuotient n lam Q w = ((Q : ℂ) ^ w * ((Gammaℝ w)⁻¹) ^ 2) *
      Gamma ((lam : ℂ) * w) ^ n := by
    unfold gammaQuotient
    rw [div_eq_mul_inv, inv_pow]
    ring
  rw [e, norm_mul, norm_pow]
  calc ‖(Q : ℂ) ^ w * ((Gammaℝ w)⁻¹) ^ 2‖ * ‖Gamma ((lam : ℂ) * w)‖ ^ n
      ≤ Real.exp (CA * (1 + ‖w‖) ^ 2) * Real.exp (M * (1 + ‖w‖) ^ 2) ^ n := by
        gcongr
        · exact hA w
        · exact hG w hw
    _ = Real.exp ((CA + n * M) * (1 + ‖w‖) ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

end B0159
