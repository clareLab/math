module

public import B0072.Basic
public import SelbergOrthogonality.TwistPrimitive.GammaLog
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology B0072

theorem sum_range_norm_inv_add_sq_le {z : ℂ} (hb : 0 < |z.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖((z + n) ^ 2)⁻¹‖ ≤
      (2 + 1 / (2 * |z.im| ^ 2)) * Real.pi / |z.im| := by
  set b := |z.im|
  set K := 2 + 1 / (2 * b ^ 2)
  have hK : 0 < K := by positivity
  have hb2 : z.im ^ 2 = b ^ 2 := (sq_abs _).symm
  have hterm : ∀ n : ℕ, ‖((z + n) ^ 2)⁻¹‖ = 1 / ((z.re + n) ^ 2 + b ^ 2) := by
    intro n
    rw [norm_inv, norm_pow, Selberg.norm_add_nat_sq, hb2, one_div]
  set f : ℕ → ℝ := fun n => Real.arctan ((z.re + n - 1 / 2) / b)
  have hstep : ∀ n : ℕ, ‖((z + n) ^ 2)⁻¹‖ ≤ K / b * (f (n + 1) - f n) := by
    intro n
    rw [hterm]
    have h := Selberg.arctan_step_le (a := z.re + n) hb
    have e1 : f (n + 1) = Real.arctan ((z.re + n + 1 / 2) / b) := by
      simp only [f]
      push_cast
      ring_nf
    rw [e1]
    have hX : 0 < (z.re + n) ^ 2 + b ^ 2 := by positivity
    calc 1 / ((z.re + n) ^ 2 + b ^ 2) = K / b * (b / (K * ((z.re + n) ^ 2 + b ^ 2))) := by
          field_simp
      _ ≤ K / b * (Real.arctan ((z.re + n + 1 / 2) / b) -
            Real.arctan ((z.re + n - 1 / 2) / b)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
  refine (Finset.sum_le_sum (fun n _ => hstep n)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub f N]
  have h1 := Real.arctan_lt_pi_div_two ((z.re + N - 1 / 2) / b)
  have h2 := Real.neg_pi_div_two_lt_arctan ((z.re + (0 : ℕ) - 1 / 2) / b)
  have h3 : f N - f 0 ≤ Real.pi := by
    simp only [f]
    linarith
  calc K / b * (f N - f 0) ≤ K / b * Real.pi := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = K * Real.pi / b := by ring

theorem norm_trigammaSeries_sub_inv_le {z : ℂ} (hb : 1 ≤ |z.im|) :
    ‖Selberg.trigammaSeries z - z⁻¹‖ ≤ 3 * Real.pi / |z.im| ^ 2 := by
  set b := |z.im| with hbdef
  have hb0 : 0 < b := by linarith
  have hne : ∀ n : ℕ, z + n ≠ 0 := fun n h => by
    have := congrArg Complex.im h
    simp only [add_im, natCast_im, add_zero, zero_im] at this
    rw [hbdef, this, abs_zero] at hb
    linarith
  have hne1 : ∀ n : ℕ, z + n + 1 ≠ 0 := fun n => by
    have := hne (n + 1)
    push_cast at this
    rwa [← add_assoc] at this
  have hnb : ∀ n : ℕ, b ≤ ‖z + n + 1‖ := fun n => by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [hbdef]
  set D : ℕ → ℂ := fun n => ((z + n) ^ 2)⁻¹ - ((z + n)⁻¹ - (z + n + 1)⁻¹) with hD
  have hDn : ∀ n : ℕ, ‖D n‖ ≤ ‖((z + n) ^ 2)⁻¹‖ / b := fun n => by
    have e : D n = ((z + n) ^ 2)⁻¹ * (z + n + 1)⁻¹ := by
      simp only [hD]
      field_simp [hne n, hne1 n]
      ring
    rw [e, norm_mul, norm_inv (z + n + 1), div_eq_mul_inv]
    gcongr
    exact hnb n
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖((z + n) ^ 2)⁻¹‖ ≤ 3 * Real.pi / b := by
    intro N
    refine (sum_range_norm_inv_add_sq_le (by rwa [← hbdef]) N).trans ?_
    have hK : 2 + 1 / (2 * b ^ 2) ≤ 3 := by
      have : 1 ≤ b ^ 2 := by nlinarith
      have : 1 / (2 * b ^ 2) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    gcongr
  have hsA : Summable fun n : ℕ => ‖((z + n) ^ 2)⁻¹‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart
  have hsD : Summable fun n : ℕ => ‖D n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDn (hsA.div_const b)
  have hA := Selberg.trigammaSeries_summable z
  have hT : Summable fun n : ℕ => (z + n)⁻¹ - (z + n + 1)⁻¹ :=
    (hA.sub hsD.of_norm).congr fun n => by simp [hD]
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((z + n)⁻¹ - (z + n + 1)⁻¹))
      atTop (𝓝 z⁻¹) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((z + n)⁻¹ - (z + n + 1)⁻¹) = z⁻¹ - (z + N)⁻¹ := by
      intro N
      have := Finset.sum_range_sub' (fun n : ℕ => (z + n)⁻¹) N
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_assoc]
    simp_rw [e]
    have h0 : Tendsto (fun N : ℕ => (z + N)⁻¹) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ => ((N : ℝ) + -‖z‖)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine squeeze_zero_norm' ?_ ha
      filter_upwards [eventually_gt_atTop ⌈‖z‖⌉₊] with N hN
      have hN' : ‖z‖ < N := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN)
      have hl : (N : ℝ) + -‖z‖ ≤ ‖z + N‖ := by
        have := norm_sub_norm_le ((N : ℂ)) (-z)
        rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast, add_comm] at this
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hl
    simpa using h0.const_sub z⁻¹
  have hTs : HasSum (fun n : ℕ => (z + n)⁻¹ - (z + n + 1)⁻¹) z⁻¹ :=
    (hT.hasSum_iff_tendsto_nat).mpr hlim
  have hdiff : Selberg.trigammaSeries z - z⁻¹ = ∑' n, D n := by
    rw [Selberg.trigammaSeries, ← hTs.tsum_eq, ← hA.tsum_sub hT]
  rw [hdiff]
  refine (norm_tsum_le_tsum_norm hsD).trans ?_
  calc ∑' n, ‖D n‖ ≤ ∑' n : ℕ, ‖((z + n) ^ 2)⁻¹‖ / b := hsD.tsum_le_tsum hDn (hsA.div_const b)
    _ = (∑' n : ℕ, ‖((z + n) ^ 2)⁻¹‖) / b := tsum_div_const
    _ ≤ (3 * Real.pi / b) / b := by
        gcongr
        exact Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart
    _ = 3 * Real.pi / b ^ 2 := by ring
theorem abs_phase_term_sub_le {l a b c t : ℝ} (hl : 0 < l) (ht : 1 ≤ t) (hb : b = l * t + c)
    (hb2 : l * t / 2 ≤ b) :
    |l ^ 2 * b / (a ^ 2 + b ^ 2) - l / t| ≤ (2 * |c| + 4 * a ^ 2 / l) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by
    have : 0 < l * t := by positivity
    linarith
  have hD : 0 < a ^ 2 + b ^ 2 := by positivity
  have e : l ^ 2 * b / (a ^ 2 + b ^ 2) - l / t =
      -(l * (b * c + a ^ 2)) / (t * (a ^ 2 + b ^ 2)) := by
    rw [div_sub_div _ _ hD.ne' ht0.ne']
    congr 1
    · rw [hb]
      ring
    · ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < t * (a ^ 2 + b ^ 2)), abs_mul,
    abs_of_pos hl]
  have h1 : |b * c + a ^ 2| ≤ b * |c| + a ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hb0, abs_of_nonneg (sq_nonneg a)]
  have h2 : l * |b * c + a ^ 2| / (t * (a ^ 2 + b ^ 2)) ≤ l * (b * |c| + a ^ 2) / (t * b ^ 2) := by
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    gcongr
    nlinarith [sq_nonneg a]
  refine h2.trans ?_
  have hlb : l * t ≤ 2 * b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc0 := abs_nonneg c
  have ha0 := sq_nonneg a
  have h3 : l * b * |c| * t ^ 2 ≤ 2 * |c| * (t * b ^ 2) := by
    have : l * t ≤ 2 * b := hlb
    nlinarith [mul_nonneg hc0 hb0.le, mul_nonneg (mul_nonneg hc0 hb0.le) ht0.le]
  have h4 : l * a ^ 2 * t ^ 2 ≤ 4 * a ^ 2 / l * (t * b ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    have : (l * t) ^ 2 ≤ (2 * b) ^ 2 := by
      have : 0 ≤ l * t := by positivity
      nlinarith
    nlinarith [mul_nonneg ha0 ht0.le, mul_nonneg ha0 (sq_nonneg (l * t))]
  nlinarith [h3, h4]

def gammaPhaseDeriv (G : GammaFactor) (t : ℝ) : ℝ := (logDeriv G.eval ((1 / 2 : ℂ) + t * I)).re

def gammaPhase (G : GammaFactor) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, gammaPhaseDeriv G τ

def gammaPhaseDeriv2 (G : GammaFactor) (t : ℝ) : ℝ :=
  -(∑ j, (G.lambda j : ℂ) ^ 2 *
    Selberg.trigammaSeries (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).im

variable (G : GammaFactor)

theorem re_line_pos (t : ℝ) : 0 < ((1 / 2 : ℂ) + t * I).re := by simp

theorem gammaArg_re_pos (j : Fin G.r) (t : ℝ) :
    0 < ((G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j).re :=
  Selberg.Explicit.gamma_arg_re_pos G.toArchimedean j (re_line_pos t)

theorem gammaPhaseDeriv_eq (t : ℝ) : gammaPhaseDeriv G t = Real.log G.Q +
    ∑ j, G.lambda j * (Complex.digamma (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).re := by
  have h := Selberg.Explicit.logDeriv_factor G.toArchimedean (re_line_pos t)
  rw [gammaPhaseDeriv, show G.eval = G.toArchimedean.factor from rfl, h]
  simp only [add_re, ofReal_re, re_sum, re_ofReal_mul]
  rfl

theorem hasDerivAt_gammaArg (j : Fin G.r) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j)
      ((G.lambda j : ℂ) * I) t := by
  have h := (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)).const_mul
    (G.lambda j : ℂ) |>.add_const (G.mu j)
  simpa using h

theorem hasDerivAt_gammaPhaseDeriv (t : ℝ) :
    HasDerivAt (gammaPhaseDeriv G) (gammaPhaseDeriv2 G t) t := by
  rw [show gammaPhaseDeriv G = fun t : ℝ => Real.log G.Q +
    ∑ j, G.lambda j * (Complex.digamma (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).re from
    funext (gammaPhaseDeriv_eq G)]
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin G.r)), HasDerivAt
      (fun t : ℝ => G.lambda j *
        (Complex.digamma (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).re)
      (G.lambda j * (Selberg.trigammaSeries (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j) *
        ((G.lambda j : ℂ) * I)).re) t := by
    intro j _
    have h1 := (Selberg.hasDerivAt_digamma
      (Selberg.mem_slitPlane_of_re_pos (gammaArg_re_pos G j t))).comp t
      (hasDerivAt_gammaArg G j t)
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul (G.lambda j)
    simpa using h2
  have hs := (HasDerivAt.fun_sum hj).const_add (Real.log G.Q)
  convert hs using 1
  simp only [gammaPhaseDeriv2, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, pow_two]
  ring
theorem continuous_gammaPhaseDeriv : Continuous (gammaPhaseDeriv G) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gammaPhaseDeriv G t).continuousAt

theorem hasDerivAt_gammaPhase (t : ℝ) : HasDerivAt (gammaPhase G) (gammaPhaseDeriv G t) t :=
  ((continuous_gammaPhaseDeriv G).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_gammaPhaseDeriv2 : Continuous (gammaPhaseDeriv2 G) := by
  unfold gammaPhaseDeriv2
  refine (Complex.continuous_im.comp (continuous_finsetSum _ fun j _ => ?_)).neg
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
  exact ContinuousAt.comp (f := fun t : ℝ => (G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j)
    (Selberg.trigammaSeries_differentiableAt (gammaArg_re_pos G j t)).continuousAt
    (hasDerivAt_gammaArg G j t).continuousAt

theorem eval_line_eq : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ t : ℝ, G.eval ((1 / 2 : ℂ) + t * I) =
    (‖G.eval ((1 / 2 : ℂ) + t * I)‖ : ℂ) * κ * cexp (gammaPhase G t * I) := by
  set A := G.toArchimedean
  have hne : ∀ t : ℝ, G.eval ((1 / 2 : ℂ) + t * I) ≠ 0 := fun t =>
    Selberg.Explicit.factor_ne_zero A (re_line_pos t)
  set L : ℝ → ℂ := fun t => logDeriv G.eval ((1 / 2 : ℂ) + t * I) with hL
  have hLc : Continuous L :=
    (Selberg.Explicit.logDeriv_factor_differentiableOn A).continuousOn.comp_continuous
      (by fun_prop) fun t => re_line_pos t
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G.eval ((1 / 2 : ℂ) + t * I))
      (L t * G.eval ((1 / 2 : ℂ) + t * I) * I) t := by
    intro t
    have h1 := (Selberg.Explicit.factor_differentiableAt A (re_line_pos t)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)
    have h3 := h1.comp t h2
    convert h3 using 1
    · rfl
    · rw [hL]
      simp only
      rw [logDeriv_apply, div_mul_cancel₀ _ (hne t)]
      rfl
  set J : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, (L τ).im with hJ
  have hJd : ∀ t, HasDerivAt J (L t).im t := fun t =>
    ((Complex.continuous_im.comp hLc).integral_hasStrictDerivAt 0 t).hasDerivAt
  set φ : ℝ → ℂ := fun t => G.eval ((1 / 2 : ℂ) + t * I) *
    cexp (-(gammaPhase G t : ℂ) * I) * cexp (J t) with hφ
  have hφd : ∀ t, HasDerivAt φ 0 t := by
    intro t
    have e2 : HasDerivAt (fun t : ℝ => cexp (-(gammaPhase G t : ℂ) * I))
        (cexp (-(gammaPhase G t : ℂ) * I) * (-(gammaPhaseDeriv G t : ℂ) * I)) t :=
      (((hasDerivAt_gammaPhase G t).ofReal_comp).neg.mul_const I).cexp
    have e3 : HasDerivAt (fun t : ℝ => cexp (J t : ℂ)) (cexp (J t) * ((L t).im : ℂ)) t :=
      ((hJd t).ofReal_comp).cexp
    have h := ((hG t).mul e2).mul e3
    convert h using 1
    have hcancel : L t * I - ((L t).re : ℂ) * I + ((L t).im : ℂ) = 0 := by
      apply Complex.ext <;> simp
    simp only [gammaPhaseDeriv, Pi.mul_apply]
    linear_combination (-(G.eval ((1 / 2 : ℂ) + t * I) * cexp (-(gammaPhase G t : ℂ) * I) *
      cexp (J t))) * hcancel
  have hconst : ∀ t, φ t = φ 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hφd t).differentiableAt) (fun t => (hφd t).deriv) t 0
  set c := φ 0 with hc
  have hc0 : c ≠ 0 := by
    simp only [hc, hφ, gammaPhase, hJ, intervalIntegral.integral_same, ofReal_zero, neg_zero,
      zero_mul, Complex.exp_zero, mul_one]
    simpa using hne 0
  have hcn : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
  refine ⟨c / ‖c‖, by rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hcn,
    div_self hcn.ne'], fun t => ?_⟩
  have h1 : G.eval ((1 / 2 : ℂ) + t * I) =
      c * cexp (gammaPhase G t * I) * cexp (-(J t : ℂ)) := by
    have := hconst t
    rw [← this, hφ]
    simp only
    have hE : cexp (-(gammaPhase G t : ℂ) * I) * cexp (J t : ℂ) * cexp ((gammaPhase G t : ℂ) * I) *
        cexp (-(J t : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    calc G.eval ((1 / 2 : ℂ) + t * I) = G.eval ((1 / 2 : ℂ) + t * I) *
        (cexp (-(gammaPhase G t : ℂ) * I) * cexp (J t : ℂ) * cexp ((gammaPhase G t : ℂ) * I) *
          cexp (-(J t : ℂ))) := by rw [hE, mul_one]
      _ = _ := by ring
  have h2 : ‖G.eval ((1 / 2 : ℂ) + t * I)‖ = ‖c‖ * Real.exp (-J t) := by
    rw [h1, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_neg, Complex.norm_exp,
      ofReal_re]
  rw [h2, h1, ofReal_mul, Complex.ofReal_exp, ofReal_neg, div_eq_mul_inv]
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hcn.ne'
  calc c * cexp (↑(gammaPhase G t) * I) * cexp (-↑(J t)) =
      c * cexp (↑(gammaPhase G t) * I) * cexp (-↑(J t)) * ((‖c‖ : ℂ) * (‖c‖ : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ hn, mul_one]
    _ = _ := by ring
theorem gammaArg_re (j : Fin G.r) (t : ℝ) :
    ((G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j).re = G.lambda j / 2 + (G.mu j).re := by
  simp
  ring

theorem gammaArg_im (j : Fin G.r) (t : ℝ) :
    ((G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j).im = G.lambda j * t + (G.mu j).im := by
  simp

theorem abs_log_norm_gammaArg_sub_le (j : Fin G.r) {t : ℝ}
    (ht : (G.lambda j / 2 + (G.mu j).re + 2 * |(G.mu j).im|) / G.lambda j ≤ t) :
    |Real.log ‖(G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j‖ - Real.log (G.lambda j * t)|
      ≤ Real.log 2 := by
  set z := (G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j with hz
  have hl := G.lambda_pos j
  have hmu := G.mu_re_nonneg j
  have ha : 0 < G.lambda j / 2 + (G.mu j).re := by linarith
  have h1 : G.lambda j / 2 + (G.mu j).re + 2 * |(G.mu j).im| ≤ G.lambda j * t := by
    rw [div_le_iff₀ hl] at ht
    linarith
  have hlt : 0 < G.lambda j * t := by linarith [abs_nonneg (G.mu j).im]
  have hlow : G.lambda j * t / 2 ≤ ‖z‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm z)
    rw [hz, gammaArg_im]
    have := neg_abs_le (G.mu j).im
    rw [abs_of_pos (by linarith)]
    linarith
  have hup : ‖z‖ ≤ 2 * (G.lambda j * t) := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hz, gammaArg_re, gammaArg_im, abs_of_pos ha]
    have := abs_add_le (G.lambda j * t) (G.mu j).im
    rw [abs_of_pos hlt] at this
    linarith [abs_nonneg (G.mu j).im]
  have hz0 : 0 < ‖z‖ := by linarith
  rw [← Real.log_div hz0.ne' hlt.ne', abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv, inv_div]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hz0]
    linarith
  · apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hlt]
    linarith

theorem abs_gammaPhaseDeriv_sub_le : ∃ C t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    |gammaPhaseDeriv G t - G.degree / 2 * Real.log t| ≤ C := by
  set a : Fin G.r → ℝ := fun j => G.lambda j / 2 + (G.mu j).re with ha
  have ha0 : ∀ j, 0 < a j := fun j => by
    have := G.lambda_pos j
    have := G.mu_re_nonneg j
    simp only [ha]
    linarith
  set B : Fin G.r → ℝ := fun j => ∑' n : ℕ, ((a j + n) ^ 2)⁻¹ with hB
  set T : Fin G.r → ℝ := fun j => (a j + 2 * |(G.mu j).im|) / G.lambda j with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => by
    have := G.lambda_pos j
    have := ha0 j
    simp only [hT]
    positivity
  refine ⟨|Real.log G.Q| + ∑ j, G.lambda j * (B j + Real.log 2 + |Real.log (G.lambda j)|),
    1 + ∑ j, T j, by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT0 j],
    fun t ht => ?_⟩
  have hTt : ∀ j, T j ≤ t := fun j => by
    have := Finset.single_le_sum (fun j _ => hT0 j) (Finset.mem_univ j)
    linarith
  have ht1 : 1 ≤ t := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT0 j]
  have ht0 : 0 < t := by linarith
  rw [gammaPhaseDeriv_eq]
  set X : Fin G.r → ℝ := fun j =>
    (Complex.digamma (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).re -
      Real.log ‖(G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j‖ with hX
  set Y : Fin G.r → ℝ := fun j =>
    Real.log ‖(G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j‖ -
      Real.log (G.lambda j * t) with hY
  have hXb : ∀ j, |X j| ≤ B j := fun j =>
    Selberg.digamma_re_sub_log_le (ha0 j) (le_of_eq (gammaArg_re G j t).symm)
  have hYb : ∀ j, |Y j| ≤ Real.log 2 := fun j => abs_log_norm_gammaArg_sub_le G j (hTt j)
  have hlog : ∀ j, Real.log (G.lambda j * t) = Real.log (G.lambda j) + Real.log t := fun j =>
    Real.log_mul (G.lambda_pos j).ne' ht0.ne'
  have e : Real.log G.Q + ∑ j, G.lambda j *
      (Complex.digamma (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).re -
      G.degree / 2 * Real.log t =
      Real.log G.Q + ∑ j, G.lambda j * (X j + Y j + Real.log (G.lambda j)) := by
    rw [GammaFactor.degree, mul_div_cancel_left₀ _ (two_ne_zero), Finset.sum_mul, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hX, hY, hlog j]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul, abs_of_pos (G.lambda_pos j)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hXb j) (hYb j))) le_rfl)) (G.lambda_pos j).le

theorem gammaPhaseDeriv2_eq (t : ℝ) : gammaPhaseDeriv2 G t =
    ∑ j, -(G.lambda j ^ 2 *
      (Selberg.trigammaSeries (G.lambda j * ((1 / 2 : ℂ) + t * I) + G.mu j)).im) := by
  simp only [gammaPhaseDeriv2, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_im, pow_two, mul_re, ofReal_re, ofReal_im]
  ring

theorem abs_gammaPhaseDeriv2_sub_le : ∃ C t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    |gammaPhaseDeriv2 G t - G.degree / (2 * t)| ≤ C / t ^ 2 := by
  set a : Fin G.r → ℝ := fun j => G.lambda j / 2 + (G.mu j).re with ha
  set T : Fin G.r → ℝ := fun j => (2 * |(G.mu j).im| + 2) / G.lambda j with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => by
    have := G.lambda_pos j
    simp only [hT]
    positivity
  refine ⟨∑ j, (2 * |(G.mu j).im| + 4 * a j ^ 2 / G.lambda j + 12 * Real.pi), 1 + ∑ j, T j,
    by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT0 j], fun t ht => ?_⟩
  have hTt : ∀ j, T j ≤ t := fun j => by
    have := Finset.single_le_sum (fun j _ => hT0 j) (Finset.mem_univ j)
    linarith
  have ht1 : 1 ≤ t := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT0 j]
  have ht0 : 0 < t := by linarith
  set z : Fin G.r → ℂ := fun j => (G.lambda j : ℂ) * ((1 / 2 : ℂ) + t * I) + G.mu j with hz
  set b : Fin G.r → ℝ := fun j => G.lambda j * t + (G.mu j).im with hb
  have hzre : ∀ j, (z j).re = a j := fun j => gammaArg_re G j t
  have hzim : ∀ j, (z j).im = b j := fun j => gammaArg_im G j t
  have hbl : ∀ j, G.lambda j * t / 2 + 1 ≤ b j := fun j => by
    have hl := G.lambda_pos j
    have h := hTt j
    rw [hT, div_le_iff₀ hl] at h
    have := neg_abs_le (G.mu j).im
    simp only [hb]
    linarith
  have hdeg : G.degree / (2 * t) = ∑ j, G.lambda j / t := by
    rw [GammaFactor.degree, ← Finset.sum_div]
    field_simp
  rw [gammaPhaseDeriv2_eq, hdeg, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hl := G.lambda_pos j
  have hb1 : 1 ≤ b j := by
    have : 0 < G.lambda j * t := by positivity
    linarith [hbl j]
  have hb2 : G.lambda j * t / 2 ≤ b j := by linarith [hbl j]
  have hbabs : |(z j).im| = b j := by rw [hzim, abs_of_pos (by linarith)]
  have htri := norm_trigammaSeries_sub_inv_le (z := z j) (by rw [hbabs]; exact hb1)
  rw [hbabs] at htri
  have hinv : -(z j)⁻¹.im = b j / (a j ^ 2 + b j ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply, hzre, hzim]
    ring
  have hsplit : -(G.lambda j ^ 2 * (Selberg.trigammaSeries (z j)).im) - G.lambda j / t =
      (G.lambda j ^ 2 * b j / (a j ^ 2 + b j ^ 2) - G.lambda j / t) -
        G.lambda j ^ 2 * (Selberg.trigammaSeries (z j) - (z j)⁻¹).im := by
    rw [Complex.sub_im, mul_div_assoc, ← hinv]
    ring
  rw [hsplit]
  have hA := abs_phase_term_sub_le (a := a j) hl ht1 (by rw [hb]) hb2
  have hBb : |G.lambda j ^ 2 * (Selberg.trigammaSeries (z j) - (z j)⁻¹).im| ≤
      12 * Real.pi / t ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have him := (Complex.abs_im_le_norm (Selberg.trigammaSeries (z j) - (z j)⁻¹)).trans htri
    have hbsq : (G.lambda j * t) ^ 2 / 4 ≤ b j ^ 2 := by
      have : 0 ≤ G.lambda j * t / 2 := by positivity
      nlinarith
    calc G.lambda j ^ 2 * |(Selberg.trigammaSeries (z j) - (z j)⁻¹).im|
        ≤ G.lambda j ^ 2 * (3 * Real.pi / b j ^ 2) := by gcongr
      _ ≤ G.lambda j ^ 2 * (3 * Real.pi / ((G.lambda j * t) ^ 2 / 4)) := by
          gcongr
      _ = 12 * Real.pi / t ^ 2 := by
          field_simp
          ring
  calc |G.lambda j ^ 2 * b j / (a j ^ 2 + b j ^ 2) - G.lambda j / t -
        G.lambda j ^ 2 * (Selberg.trigammaSeries (z j) - (z j)⁻¹).im|
      ≤ |G.lambda j ^ 2 * b j / (a j ^ 2 + b j ^ 2) - G.lambda j / t| +
        |G.lambda j ^ 2 * (Selberg.trigammaSeries (z j) - (z j)⁻¹).im| := abs_sub _ _
    _ ≤ (2 * |(G.mu j).im| + 4 * a j ^ 2 / G.lambda j) / t ^ 2 + 12 * Real.pi / t ^ 2 :=
        add_le_add hA hBb
    _ = (2 * |(G.mu j).im| + 4 * a j ^ 2 / G.lambda j + 12 * Real.pi) / t ^ 2 := by ring

end B0123
