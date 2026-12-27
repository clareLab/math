module

public import SelbergOrthogonality.GapTwo.StdKernel
public import SelbergOrthogonality.GapTwo.StdAnalysis
public import Mathlib.Analysis.MellinInversion

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set

namespace Selberg.GapTwo.Std

open Selberg

theorem wline_not_pole (v : ℝ) (m : ℕ) : wline v ≠ -(m : ℂ) := by
  intro h
  have := congrArg Complex.re h
  rw [wline_re, cLine] at this
  simp only [Complex.neg_re, Complex.natCast_re] at this
  have h2 : (m : ℝ) = 9 / 2 := by linarith
  have h3 : (2 * m : ℝ) = 9 := by linarith
  have h4 : (2 * m : ℕ) = 9 := by exact_mod_cast h3
  omega

theorem continuous_gamma_wline : Continuous fun v : ℝ => Complex.Gamma (wline v) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have h : ContinuousAt Complex.Gamma (wline v) :=
    (Complex.differentiableAt_Gamma _ (wline_not_pole v)).continuousAt
  exact h.comp (by unfold wline; fun_prop)

theorem gamma_line_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ,
    ‖Complex.Gamma (wline v)‖ ≤ K * Real.exp (-(π / 2 * |v|)) := by
  obtain ⟨C₀, hC₀, hGa⟩ := gamma_affine
  obtain ⟨V, C, hV, hC, hG⟩ := hGa 1 (9 / 2) 1 le_rfl (by norm_num) one_ne_zero
  set V' := max V (C + 1) with hV'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -V') (b := V')).exists_bound_of_continuousOn
    continuous_gamma_wline.continuousOn
  refine ⟨max (C₀ * Real.exp (9 / 2 + 1)) (M * Real.exp (π / 2 * V')), by positivity, fun v => ?_⟩
  by_cases hv : |v| ≤ V'
  · have h1 := hM v (Set.mem_Icc.mpr (abs_le.mp hv))
    have h2 : M ≤ M * Real.exp (π / 2 * V') * Real.exp (-(π / 2 * |v|)) := by
      rw [mul_assoc, ← Real.exp_add]
      have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
      refine le_mul_of_one_le_right hM0 (Real.one_le_exp ?_)
      nlinarith [pi_pos]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  push Not at hv
  have hre : |(wline v).re| ≤ 9 / 2 := by rw [wline_re, cLine]; norm_num
  have himV : V ≤ |(wline v).im| := by rw [wline_im]; linarith [le_max_left V (C + 1)]
  obtain ⟨E, hE, hΓ⟩ := hG 0 (wline v) (by simp) hre himV
  have hw0 := wline_ne_zero v
  have hwn : C + 1 ≤ ‖wline v‖ := by
    linarith [le_max_right V (C + 1), abs_le_norm_wline v]
  have hwpos : 0 < ‖wline v‖ := by linarith [one_le_norm_wline v]
  have hE1 : E.re ≤ 1 := (Complex.re_le_norm E).trans (hE.trans ((div_le_one hwpos).mpr (by linarith)))
  simp only [zero_add, Complex.ofReal_one, one_mul] at hΓ
  rw [hΓ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₀, Complex.norm_exp]
  have hre2 : ((wline v - 1 / 2) * Complex.log (wline v) - wline v + E).re =
      (cLine - 1 / 2) * Real.log ‖wline v‖ - v * (wline v).arg - cLine + E.re := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im, wline]
  have harg : -(v * (wline v).arg) ≤ -(π / 2 * |v|) := by
    rcases le_or_gt 0 v with h0 | h0
    · have : π / 2 ≤ (wline v).arg := by
        by_contra hc
        push Not at hc
        rcases Complex.arg_lt_pi_div_two_iff.mp hc with h | h | h
        · rw [wline_re, cLine] at h; norm_num at h
        · rw [wline_im] at h; linarith
        · exact hw0 h
      rw [abs_of_nonneg h0]; nlinarith
    · have : (wline v).arg ≤ -(π / 2) := by
        by_contra hc
        push Not at hc
        rcases Complex.neg_pi_div_two_lt_arg_iff.mp hc with h | h
        · rw [wline_re, cLine] at h; norm_num at h
        · rw [wline_im] at h; linarith
      rw [abs_of_neg h0]; nlinarith
  have hlog : (cLine - 1 / 2) * Real.log ‖wline v‖ ≤ 0 := by
    rw [cLine]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg (one_le_norm_wline v))
  rw [hre2]
  calc C₀ * Real.exp ((cLine - 1 / 2) * Real.log ‖wline v‖ - v * (wline v).arg - cLine + E.re)
      ≤ C₀ * Real.exp (9 / 2 + 1 + -(π / 2 * |v|)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le
        rw [cLine] at hlog ⊢
        linarith
    _ = C₀ * Real.exp (9 / 2 + 1) * Real.exp (-(π / 2 * |v|)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

def fK (K : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ)) - ∑ k ∈ range K, (-(x : ℂ)) ^ k / (k.factorial : ℂ)

theorem hasDerivAt_fK (K : ℕ) (x : ℝ) : HasDerivAt (fK (K + 1)) (-fK K x) x := by
  have hneg : HasDerivAt (fun y : ℝ => -(y : ℂ)) (-1) x := by
    have h := ((hasDerivAt_id x).neg).ofReal_comp
    push_cast at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-(y : ℂ))) (Complex.exp (-(x : ℂ)) * (-1)) x :=
    hneg.cexp
  have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ range (K + 1), (-(y : ℂ)) ^ k / (k.factorial : ℂ))
      (∑ k ∈ range (K + 1), ((k : ℂ) * (-(x : ℂ)) ^ (k - 1) * (-1)) / (k.factorial : ℂ)) x := by
    have := HasDerivAt.sum (u := range (K + 1)) (A := fun k (y : ℝ) => (-(y : ℂ)) ^ k / (k.factorial : ℂ))
      (fun k _ => (hneg.pow k).div_const _)
    convert this using 1
    ext y
    rw [Finset.sum_apply]
  have hval : ∑ k ∈ range (K + 1), ((k : ℂ) * (-(x : ℂ)) ^ (k - 1) * (-1)) / (k.factorial : ℂ) =
      -∑ k ∈ range K, (-(x : ℂ)) ^ k / (k.factorial : ℂ) := by
    rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel]
    have hf : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * k.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hf]
    push_cast
    field_simp
  have h := hexp.sub hsum
  rw [hval] at h
  convert h using 1
  · funext y; simp only [fK, Pi.sub_apply]
  · unfold fK; ring

theorem norm_fK_le_small {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖fK K x‖ ≤ 2 * x ^ K := by
  have hn : ‖-(x : ℂ)‖ = x := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have h := Complex.exp_bound (x := -(x : ℂ)) (by rw [hn]; exact hx1) (n := K) (by omega)
  rw [hn] at h
  unfold fK
  refine h.trans ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 K)
  have hf : (1 : ℝ) ≤ K.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [mul_inv_le_iff₀ (by positivity)]
  nlinarith

theorem norm_fK_le_large {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 1 ≤ x) :
    ‖fK K x‖ ≤ (K + 1) * x ^ (K - 1) := by
  unfold fK
  have hx0 : 0 ≤ x := by linarith
  have h1 : ‖Complex.exp (-(x : ℂ))‖ ≤ x ^ (K - 1) := by
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans (one_le_pow₀ hx)
  have h2 : ∀ k ∈ range K, ‖(-(x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ x ^ (K - 1) := by
    intro k hk
    have hk : k ≤ K - 1 := by have := mem_range.mp hk; omega
    rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0,
      Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc x ^ k / k.factorial ≤ x ^ k := div_le_self (pow_nonneg hx0 k) hf
      _ ≤ x ^ (K - 1) := pow_le_pow_right₀ hx hk
  calc ‖Complex.exp (-(x : ℂ)) - ∑ k ∈ range K, (-(x : ℂ)) ^ k / (k.factorial : ℂ)‖
      ≤ ‖Complex.exp (-(x : ℂ))‖ + ∑ k ∈ range K, ‖(-(x : ℂ)) ^ k / (k.factorial : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ x ^ (K - 1) + ∑ _k ∈ range K, x ^ (K - 1) := add_le_add h1 (sum_le_sum h2)
    _ = (K + 1) * x ^ (K - 1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem continuous_fK (K : ℕ) : Continuous (fK K) := by
  unfold fK
  fun_prop

theorem mellinConvergent_fK {K : ℕ} (hK : 1 ≤ K) {w : ℂ} (h1 : -(K : ℝ) < w.re)
    (h2 : w.re < -(K : ℝ) + 1) : MellinConvergent (fK K) w := by
  unfold MellinConvergent
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • fK K t)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    refine ContinuousAt.continuousWithinAt ?_
    simp only [smul_eq_mul]
    refine ContinuousAt.mul ?_ (continuous_fK K).continuousAt
    exact Complex.continuousAt_ofReal_cpow_const t (w - 1) (Or.inr (ne_of_gt ht))
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hnorm : ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ (w - 1) • fK K t‖ = t ^ (w.re - 1) * ‖fK K t‖ := by
    intro t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (w.re - 1 + K)) (Set.Ioc 0 1) := by
      refine Integrable.const_mul ?_ 2
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).congr_set_ae
        Ioo_ae_eq_Ioc.symm
    refine hint.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [hnorm t ht.1]
    have := norm_fK_le_small hK ht.1.le ht.2
    calc t ^ (w.re - 1) * ‖fK K t‖ ≤ t ^ (w.re - 1) * (2 * t ^ K) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht.1.le _)
      _ = 2 * t ^ (w.re - 1 + K) := by
          rw [Real.rpow_add ht.1, Real.rpow_natCast]; ring
  · have hint : IntegrableOn (fun t : ℝ => (K + 1) * t ^ (w.re - 1 + (K - 1 : ℕ))) (Set.Ioi 1) := by
      refine Integrable.const_mul ?_ _
      refine (integrableOn_Ioi_rpow_iff zero_lt_one).mpr ?_
      have : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
      rw [this]; linarith
    refine hint.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [hnorm t ht0]
    have := norm_fK_le_large hK (le_of_lt ht)
    calc t ^ (w.re - 1) * ‖fK K t‖ ≤ t ^ (w.re - 1) * ((K + 1) * t ^ (K - 1)) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht0.le _)
      _ = (K + 1) * t ^ (w.re - 1 + (K - 1 : ℕ)) := by
          rw [Real.rpow_add ht0, Real.rpow_natCast]; ring

theorem mellin_fK_zero {w : ℂ} (hw : 0 < w.re) : mellin (fK 0) w = Complex.Gamma w := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral_eq_mellin]
  congr 1
  funext x
  simp [fK, Complex.ofReal_exp]

theorem mellinConvergent_fK_zero {w : ℂ} (hw : 0 < w.re) : MellinConvergent (fK 0) w := by
  unfold MellinConvergent
  refine (Complex.GammaIntegral_convergent hw).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [fK, Complex.ofReal_exp, smul_eq_mul, mul_comm]

theorem mellinConvergent_fK_any (K : ℕ) {w : ℂ} (h1 : -(K : ℝ) < w.re)
    (h2 : K = 0 ∨ w.re < -(K : ℝ) + 1) : MellinConvergent (fK K) w := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact mellinConvergent_fK_zero (by simpa using h1)
  · exact mellinConvergent_fK hK h1 (h2.resolve_left (by omega))

theorem norm_fK_le_small' (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖fK K x‖ ≤ 2 * x ^ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp only [fK, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)]
  · exact norm_fK_le_small hK hx0 hx1

theorem mellin_fK_succ (K : ℕ) {w : ℂ} (h1 : -((K : ℝ) + 1) < w.re) (h2 : w.re < -(K : ℝ)) :
    mellin (fK (K + 1)) w = (1 / w) * mellin (fK K) (w + 1) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at h2; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fK (K + 1)) (-fK K x) x :=
    fun x _ => hasDerivAt_fK K x
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => (y : ℂ) ^ w / w) ((x : ℂ) ^ (w - 1)) x := by
    intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hw0).div_const w
    convert h using 1
    field_simp
  have hc1 : MellinConvergent (fK (K + 1)) w :=
    mellinConvergent_fK (by omega) (by push_cast; linarith) (by push_cast; linarith)
  have hc0 : MellinConvergent (fK K) (w + 1) := by
    refine mellinConvergent_fK_any K ?_ ?_
    · simp only [Complex.add_re, Complex.one_re]; linarith
    · rcases Nat.eq_zero_or_pos K with hK | hK
      · exact Or.inl hK
      · right; simp only [Complex.add_re, Complex.one_re]; linarith
  have huv' : IntegrableOn (fK (K + 1) * fun x : ℝ => (x : ℂ) ^ (w - 1)) (Set.Ioi 0) := by
    refine hc1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]
  have hu'v : IntegrableOn ((fun x => -fK K x) * fun x : ℝ => (x : ℂ) ^ w / w) (Set.Ioi 0) := by
    have := hc0.const_smul (-(1 / w))
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, smul_eq_mul, add_sub_cancel_right]
    field_simp
  have hzero : Tendsto (fK (K + 1) * fun x : ℝ => (x : ℂ) ^ w / w) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < (K : ℝ) + 1 + w.re := by linarith
    have hlim : Tendsto (fun x : ℝ => 2 / ‖w‖ * x ^ ((K : ℝ) + 1 + w.re)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [Real.zero_rpow hp.ne'] at this
      simpa using this.const_mul (2 / ‖w‖)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [Pi.mul_apply, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    have h := norm_fK_le_small' (K + 1) hx.1.le hx.2.le
    calc ‖fK (K + 1) x‖ * (x ^ w.re / ‖w‖) ≤ 2 * x ^ (K + 1) * (x ^ w.re / ‖w‖) :=
          mul_le_mul_of_nonneg_right h (div_nonneg (Real.rpow_nonneg hx.1.le _) (norm_nonneg _))
      _ = 2 / ‖w‖ * x ^ ((K : ℝ) + 1 + w.re) := by
          rw [Real.rpow_add hx.1, ← Real.rpow_natCast]; push_cast; ring
  have hinf : Tendsto (fK (K + 1) * fun x : ℝ => (x : ℂ) ^ w / w) atTop (𝓝 0) := by
    have hp : 0 < -((K : ℝ) + w.re) := by linarith
    have hlim : Tendsto (fun x : ℝ => ((K : ℝ) + 2) / ‖w‖ * x ^ (-(-((K : ℝ) + w.re)))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul (((K : ℝ) + 2) / ‖w‖)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [Pi.mul_apply, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have h := norm_fK_le_large (K := K + 1) (by omega) hx
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    calc ‖fK (K + 1) x‖ * (x ^ w.re / ‖w‖) ≤ ((K : ℝ) + 1 + 1) * x ^ K * (x ^ w.re / ‖w‖) :=
          mul_le_mul_of_nonneg_right h (div_nonneg (Real.rpow_nonneg hx0.le _) (norm_nonneg _))
      _ = ((K : ℝ) + 2) / ‖w‖ * x ^ (-(-((K : ℝ) + w.re))) := by
          rw [neg_neg, Real.rpow_add hx0, Real.rpow_natCast]; ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  unfold mellin
  have e1 : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • fK (K + 1) t =
      ∫ x in Set.Ioi (0 : ℝ), fK (K + 1) x * (x : ℂ) ^ (w - 1) := by
    congr 1; funext t; rw [smul_eq_mul, mul_comm]
  have e2 : ∫ x in Set.Ioi (0 : ℝ), -fK K x * ((x : ℂ) ^ w / w) =
      -(1 / w) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + 1 - 1) • fK K t := by
    rw [← integral_const_mul]
    congr 1; funext t
    rw [smul_eq_mul, add_sub_cancel_right]
    field_simp
  rw [e1, key, e2]
  ring

theorem mellin_fK_eq_gamma (J : ℕ) {w : ℂ} (h1 : -((J : ℝ) + 1) < w.re) (h2 : w.re < -(J : ℝ)) :
    mellin (fK (J + 1)) w = Complex.Gamma w := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at h2; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  induction J generalizing w with
  | zero =>
    rw [mellin_fK_succ 0 (by simpa using h1) (by simpa using h2), mellin_fK_zero (by
      simp only [Complex.add_re, Complex.one_re]; simp at h1; linarith)]
    rw [Complex.Gamma_add_one w hw0]
    field_simp
  | succ J ih =>
    have h1' : -(((J + 1 : ℕ) : ℝ) + 1) < w.re := h1
    rw [mellin_fK_succ (J + 1) h1' h2]
    rw [ih (by simp only [Complex.add_re, Complex.one_re]; push_cast at h1 ⊢; linarith)
      (by simp only [Complex.add_re, Complex.one_re]; push_cast at h2 ⊢; linarith)
      (by intro h; have := congrArg Complex.re h; simp at this; push_cast at h2; linarith)]
    rw [Complex.Gamma_add_one w hw0]
    field_simp

theorem integrable_gamma_wline : Integrable fun t : ℝ => Complex.Gamma (wline t) := by
  obtain ⟨K, hK, hb⟩ := gamma_line_bound
  refine ((std_integrable_exp_neg_abs (c := π / 2) (by positivity)).const_mul K).mono'
    continuous_gamma_wline.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  exact hb t

theorem fK_five_eq {x : ℝ} (hx : 0 < x) :
    fK 5 x = (1 / (2 * π) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ (-wline t) * Complex.Gamma (wline t) := by
  have hstrip : ∀ t : ℝ, ((cLine : ℂ) + t * Complex.I).re = cLine := fun t => by simp
  have hm : ∀ t : ℝ, mellin (fK 5) ((cLine : ℂ) + t * Complex.I) = Complex.Gamma (wline t) := by
    intro t
    refine mellin_fK_eq_gamma 4 ?_ ?_ <;> rw [hstrip t, cLine] <;> norm_num
  have hconv : MellinConvergent (fK 5) (cLine : ℂ) :=
    mellinConvergent_fK (by norm_num) (by simp [cLine]; norm_num) (by simp [cLine]; norm_num)
  have hvert : Complex.VerticalIntegrable (mellin (fK 5)) cLine := by
    unfold Complex.VerticalIntegrable
    simp only [hm]
    exact integrable_gamma_wline
  have h := mellinInv_mellin_eq cLine (fK 5) hx hconv hvert (continuous_fK 5).continuousAt
  rw [← h, mellinInv]
  simp only [hm, smul_eq_mul, Complex.real_smul]
  push_cast
  rfl

def FK5 (y : ℂ) : ℂ := Complex.exp (-y) - ∑ k ∈ range 5, (-y) ^ k / (k.factorial : ℂ)

theorem differentiable_FK5 : Differentiable ℂ FK5 := by
  unfold FK5; fun_prop

theorem abs_arg_le_of_re_gt {y : ℂ} {η : ℝ} (hη : 0 < η) (hy : η * ‖y‖ < y.re) :
    |y.arg| ≤ Real.arccos η := by
  have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hcos : η < Real.cos |y.arg| := by
    rw [Real.cos_abs, Complex.cos_arg hy0, lt_div_iff₀ hn]
    linarith
  have h1 := Real.arccos_cos (abs_nonneg y.arg) (Complex.abs_arg_le_pi y)
  rw [← h1]
  exact (Real.arccos_lt_arccos (by linarith) hcos (Real.cos_le_one _)).le

theorem FK5_eq {y : ℂ} (hy : 0 < y.re) :
    FK5 y = (1 / (2 * π) : ℂ) * ∫ t : ℝ, y ^ (-wline t) * Complex.Gamma (wline t) := by
  set H : Set ℂ := {y | 0 < y.re} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨K, hK, hb⟩ := gamma_line_bound
  have hG : DifferentiableOn ℂ (fun y => ∫ t : ℝ, y ^ (-wline t) * Complex.Gamma (wline t)) H := by
    intro y₀ hy₀
    have hy₀0 : y₀ ≠ 0 := by intro h; rw [h] at hy₀; simp [hH] at hy₀
    have hn0 : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀0
    have hre0 : 0 < y₀.re := hy₀
    set η := y₀.re / (2 * ‖y₀‖) with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 := by
      rw [hη, div_le_one (by positivity)]
      linarith [Complex.re_le_norm y₀]
    set R := ‖y₀‖ + 1 with hR
    set U : Set ℂ := {y | η * ‖y‖ < y.re ∧ ‖y‖ < R} with hU
    have hUo : IsOpen U := (isOpen_lt (continuous_const.mul continuous_norm) Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hy₀U : y₀ ∈ U := by
      refine ⟨?_, by rw [hR]; linarith⟩
      rw [hη]; field_simp; nlinarith [hre0]
    set θ := Real.arccos η with hθ
    have hθ : θ < π / 2 := Real.arccos_lt_pi_div_two.mpr hη0
    have hbound : ∀ y ∈ U, ∀ t : ℝ, ‖y ^ (-wline t) * Complex.Gamma (wline t)‖ ≤
        R ^ (9 / 2 : ℝ) * K * Real.exp (-((π / 2 - θ) * |t|)) := by
      intro y hyU t
      have hyne : y ≠ 0 := by intro h; have := hyU.1; rw [h] at this; simp at this
      have harg := abs_arg_le_of_re_gt hη0 hyU.1
      rw [norm_mul, Complex.norm_cpow_of_ne_zero hyne]
      have hre : (-wline t).re = 9 / 2 := by rw [Complex.neg_re, wline_re, cLine]; norm_num
      have him : (-wline t).im = -t := by rw [Complex.neg_im, wline_im]
      rw [hre, him]
      have h1 : ‖y‖ ^ (9 / 2 : ℝ) ≤ R ^ (9 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hyU.2.le (by norm_num)
      have h2 : 1 / Real.exp (y.arg * -t) ≤ Real.exp (θ * |t|) := by
        rw [one_div, ← Real.exp_neg, Real.exp_le_exp]
        have : -(y.arg * -t) ≤ |y.arg| * |t| := by
          rw [mul_neg, neg_neg, ← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg t]
      calc ‖y‖ ^ (9 / 2 : ℝ) / Real.exp (y.arg * -t) * ‖Complex.Gamma (wline t)‖
          ≤ R ^ (9 / 2 : ℝ) * Real.exp (θ * |t|) * (K * Real.exp (-(π / 2 * |t|))) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) (hb t) (norm_nonneg _)
              (by positivity)
        _ = R ^ (9 / 2 : ℝ) * K * Real.exp (-((π / 2 - θ) * |t|)) := by
            rw [mul_assoc (R ^ (9 / 2 : ℝ)), mul_assoc (R ^ (9 / 2 : ℝ)), mul_left_comm (Real.exp _) K,
              ← Real.exp_add]
            ring_nf
    have hdiffU := differentiableOn_integral_of_dominated (μ := volume) hUo
      (b := fun t => R ^ (9 / 2 : ℝ) * K * Real.exp (-((π / 2 - θ) * |t|)))
      ((std_integrable_exp_neg_abs (c := π / 2 - θ) (by linarith)).const_mul _)
      (fun y hyU => by
        have hyne : y ≠ 0 := by intro h; have := hyU.1; rw [h] at this; simp at this
        refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul ?_ continuous_gamma_wline
        exact (show Continuous (fun t : ℝ => -wline t) by unfold wline; fun_prop).const_cpow
          (Or.inl hyne))
      (fun t y hyU => by
        have hre : 0 < y.re := lt_of_le_of_lt (by positivity) hyU.1
        exact ((differentiableAt_id.cpow_const (Or.inl hre)).mul_const _).differentiableWithinAt)
      hbound
    exact (hdiffU.differentiableAt (hUo.mem_nhds hy₀U)).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ FK5 H := (differentiable_FK5.differentiableOn).analyticOnNhd hHo
  have hg : AnalyticOnNhd ℂ (fun y => (1 / (2 * π) : ℂ) * ∫ t : ℝ, y ^ (-wline t) *
      Complex.Gamma (wline t)) H := ((hG.const_mul _)).analyticOnNhd hHo
  have hconn : IsPreconnected H := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ H := by simp [hH]
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hconn h1 ?_ hy
  have hseq : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (Complex.continuous_ofReal.tendsto (1 + 0)).comp (h0.const_add 1)
      rw [add_zero, Complex.ofReal_one] at h2
      exact h2
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at this
      have : 1 / ((n : ℝ) + 1) = 0 := by linarith
      rw [one_div, inv_eq_zero] at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine hseq.frequently (Eventually.of_forall fun n => ?_).frequently
  have hx : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
  have := fK_five_eq hx
  simp only [fK] at this
  simp only [FK5]
  rw [this]

end Selberg.GapTwo.Std
