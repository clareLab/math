module

public import B0095.Digamma
public import SelbergOrthogonality.ShortPrimes.Main
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

theorem riemannZeta_zero_re_eq_half {s : ℂ} (h : riemannZeta s = 0) (him : s.im ≠ 0) :
    s.re = 1 / 2 := by
  refine Theorems.riemannHypothesis s h ?_ ?_
  · rintro ⟨n, hn⟩
    apply him
    rw [hn]
    simp
  · rintro rfl
    simp at him

theorem riemannZeta_ne_zero_of_im_ne_zero {s : ℂ} (him : s.im ≠ 0) (hre : s.re ≠ 1 / 2) :
    riemannZeta s ≠ 0 := fun h => hre (riemannZeta_zero_re_eq_half h him)

theorem riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (h1 : -2 < s.re) (h2 : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h2).mp h
  have := congrArg Complex.re hn
  simp at this
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem gammaℝ_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s / 2 ≠ -n) : Gammaℝ s ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hs n (by rw [hn]; ring)

theorem gammaℝ_eq (s : ℂ) : Gammaℝ s = (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := Gammaℝ_def s

theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s / 2 ≠ -n) :
    HasDerivAt Gammaℝ ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2) *
      Gamma (s / 2) + (Real.pi : ℂ) ^ (-s / 2) * (deriv Gamma (s / 2) * (1 / 2))) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_neg s).div_const 2).const_cpow (Or.inl hpi)
  have hd2 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (s / 2) * (1 / 2)) s :=
    (differentiableAt_Gamma _ hs).hasDerivAt.comp s ((hasDerivAt_id s).div_const 2)
  have heq : Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext gammaℝ_eq
  rw [heq]
  exact hd1.mul hd2

theorem logDeriv_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s / 2 ≠ -n) :
    logDeriv Gammaℝ s = -(Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero hs
  have hp : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hpi]
    exact Complex.exp_ne_zero _
  rw [logDeriv_apply, (hasDerivAt_Gammaℝ hs).deriv, gammaℝ_eq, digamma_def, logDeriv_apply,
    ofReal_log Real.pi_pos.le]
  field_simp

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s / 2 ≠ -n) :
    DifferentiableAt ℂ Gammaℝ s :=
  (hasDerivAt_Gammaℝ hs).differentiableAt

theorem completedRiemannZeta_eq_mul {s : ℂ} (hs : s ≠ 0) (hG : Gammaℝ s ≠ 0) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs]
  field_simp

theorem logDeriv_completedRiemannZeta_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hg : ∀ n : ℕ, z / 2 ≠ -n) (h0 : riemannZeta z ≠ 0) :
    logDeriv completedRiemannZeta z = logDeriv Gammaℝ z + logDeriv riemannZeta z := by
  have hG := gammaℝ_ne_zero hg
  have hev : completedRiemannZeta =ᶠ[𝓝 z] fun s => Gammaℝ s * riemannZeta s := by
    filter_upwards [eventually_ne_nhds hz0,
      (differentiableAt_Gammaℝ hg).continuousAt.eventually_ne hG] with s hs0 hsG
    exact completedRiemannZeta_eq_mul hs0 hsG
  rw [logDeriv_apply, logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds,
    deriv_fun_mul (differentiableAt_Gammaℝ hg) (differentiableAt_riemannZeta hz1)]
  field_simp

theorem logDeriv_completedRiemannZeta_one_sub (z : ℂ) :
    logDeriv completedRiemannZeta z = -logDeriv completedRiemannZeta (1 - z) := by
  have hfun : completedRiemannZeta = fun s => completedRiemannZeta (1 - s) :=
    funext fun s => (completedRiemannZeta_one_sub s).symm
  have hd : deriv completedRiemannZeta z = -deriv completedRiemannZeta (1 - z) := by
    calc deriv completedRiemannZeta z = deriv (fun s => completedRiemannZeta (1 - s)) z := by
          rw [← hfun]
      _ = _ := deriv_comp_const_sub (f := completedRiemannZeta) (a := 1) (x := z)
  rw [logDeriv_apply, logDeriv_apply, hd, completedRiemannZeta_one_sub z]
  ring

def digammaPair (z : ℂ) : ℂ := (digamma (z / 2) + digamma ((1 - z) / 2)) / 2

theorem neg_logDeriv_riemannZeta_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hg1 : ∀ n : ℕ, z / 2 ≠ -n) (hg2 : ∀ n : ℕ, (1 - z) / 2 ≠ -n)
    (h1 : riemannZeta z ≠ 0) (h2 : riemannZeta (1 - z) ≠ 0) :
    -logDeriv riemannZeta z =
      logDeriv riemannZeta (1 - z) - (Real.log Real.pi : ℂ) + digammaPair z := by
  have hz0' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hz1' : 1 - z ≠ 1 := fun h => hz0 (by linear_combination -h)
  have e1 := logDeriv_completedRiemannZeta_eq hz0 hz1 hg1 h1
  have e2 := logDeriv_completedRiemannZeta_eq hz0' hz1' hg2 h2
  have e3 := logDeriv_completedRiemannZeta_one_sub z
  rw [logDeriv_Gammaℝ hg1] at e1
  rw [logDeriv_Gammaℝ hg2] at e2
  rw [e1, e2] at e3
  unfold digammaPair
  linear_combination -e3

def vonMangoldtSum (σ : ℝ) : ℝ := ∑' n : ℕ, ‖LSeries.term ↗Λ (σ : ℂ) n‖

theorem norm_logDeriv_riemannZeta_le {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ vonMangoldtSum σ := by
  have h1 : 1 < s.re := lt_of_lt_of_le hσ hs
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  have he : logDeriv riemannZeta s = -LSeries ↗Λ s := by
    rw [hL, logDeriv_apply]
    ring
  rw [he, norm_neg, LSeries]
  refine (norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm).trans ?_
  exact Summable.tsum_le_tsum
    (fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm

theorem vonMangoldtSum_nonneg (σ : ℝ) : 0 ≤ vonMangoldtSum σ :=
  tsum_nonneg fun _ => norm_nonneg _

theorem digammaPair_bound {z : ℂ} (h1 : -(3 / 4) ≤ z.re) (h2 : z.re ≤ 7 / 4)
    (h3 : 1 / 2 ≤ ‖z‖) (h4 : 1 / 2 ≤ ‖1 - z‖) :
    |(digammaPair z).re - Real.log (1 + (z.im / 2) ^ 2) / 2| ≤ digammaStripConstant ∧
      |(digammaPair z).im| ≤ digammaStripConstant := by
  have ha := digamma_strip_bound (w := z / 2) (by simp; linarith) (by simp; linarith)
    (by rw [norm_div, RCLike.norm_ofNat]; linarith)
  have hb := digamma_strip_bound (w := (1 - z) / 2) (by simp; linarith) (by simp; linarith)
    (by rw [norm_div, RCLike.norm_ofNat]; linarith)
  have hi1 : (z / 2).im = z.im / 2 := by simp
  have hi2 : ((1 - z) / 2).im ^ 2 = (z.im / 2) ^ 2 := by simp; ring
  rw [hi1] at ha
  rw [hi2] at hb
  unfold digammaPair
  constructor
  · have e : ((digamma (z / 2) + digamma ((1 - z) / 2)) / 2).re -
        Real.log (1 + (z.im / 2) ^ 2) / 2 =
        (((digamma (z / 2)).re - Real.log (1 + (z.im / 2) ^ 2) / 2) +
          ((digamma ((1 - z) / 2)).re - Real.log (1 + (z.im / 2) ^ 2) / 2)) / 2 := by
      simp only [div_ofNat_re, add_re]
      ring
    rw [e, abs_div, abs_two]
    have := abs_add_le ((digamma (z / 2)).re - Real.log (1 + (z.im / 2) ^ 2) / 2)
      ((digamma ((1 - z) / 2)).re - Real.log (1 + (z.im / 2) ^ 2) / 2)
    linarith [ha.1, hb.1]
  · have e : ((digamma (z / 2) + digamma ((1 - z) / 2)) / 2).im =
        ((digamma (z / 2)).im + (digamma ((1 - z) / 2)).im) / 2 := by
      simp only [div_ofNat_im, add_im]
    rw [e, abs_div, abs_two]
    have := abs_add_le (digamma (z / 2)).im (digamma ((1 - z) / 2)).im
    linarith [ha.2, hb.2]

theorem norm_digammaPair_le {z : ℂ} (h1 : -(3 / 4) ≤ z.re) (h2 : z.re ≤ 7 / 4)
    (h3 : 1 / 2 ≤ ‖z‖) (h4 : 1 / 2 ≤ ‖1 - z‖) :
    ‖digammaPair z‖ ≤ Real.log (1 + (z.im / 2) ^ 2) / 2 + 2 * digammaStripConstant := by
  have hb := digammaPair_bound h1 h2 h3 h4
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have := (abs_le.mp hb.1).2
  have hre : |(digammaPair z).re| ≤ Real.log (1 + (z.im / 2) ^ 2) / 2 + digammaStripConstant := by
    rw [abs_le]
    have hl : 0 ≤ Real.log (1 + (z.im / 2) ^ 2) := Real.log_nonneg (by nlinarith)
    have := (abs_le.mp hb.1).1
    constructor <;> linarith
  linarith [hb.2]

theorem log_one_add_sq_div_le (y : ℝ) : Real.log (1 + (y / 2) ^ 2) / 2 ≤ Real.log (|y| + 2) := by
  have h : 1 + (y / 2) ^ 2 ≤ (|y| + 2) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have : 0 ≤ Real.log (1 + (y / 2) ^ 2) := Real.log_nonneg (by nlinarith)
  linarith

theorem log_one_add_sq_div_le_abs (y : ℝ) : Real.log (1 + (y / 2) ^ 2) / 2 ≤ |y| := by
  have h : 1 + (y / 2) ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)
  linarith

def logDerivLeftConstant : ℝ :=
  vonMangoldtSum (3 / 2) + Real.log Real.pi + 2 * digammaStripConstant

theorem norm_logDeriv_riemannZeta_left (t : ℝ) :
    ‖logDeriv riemannZeta ((-(1 / 2) : ℝ) + t * I)‖ ≤
      Real.log (|t| + 2) + logDerivLeftConstant := by
  set z : ℂ := (-(1 / 2) : ℝ) + t * I with hz
  have hre : z.re = -(1 / 2) := by simp [hz]
  have him : z.im = t := by simp [hz]
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre; norm_num at hre
  have hz1 : z ≠ 1 := fun h => by rw [h, one_re] at hre; norm_num at hre
  have hg1 : ∀ n : ℕ, z / 2 ≠ -n := fun n h => by
    have h' := congrArg Complex.re h
    have e1 : (z / 2).re = -(1 / 4) := by rw [div_ofNat_re, hre]; norm_num
    rw [e1, neg_re, natCast_re] at h'
    have h4 : ((4 * n : ℕ) : ℝ) = 1 := by push_cast; linarith
    have : 4 * n = 1 := by exact_mod_cast h4
    omega
  have hg2 : ∀ n : ℕ, (1 - z) / 2 ≠ -n := fun n h => by
    have h' := congrArg Complex.re h
    have e1 : ((1 - z) / 2).re = 3 / 4 := by rw [div_ofNat_re, sub_re, one_re, hre]; norm_num
    rw [e1, neg_re, natCast_re] at h'
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_re_nonpos (by rw [hre]; norm_num)
    (by rw [hre]; norm_num)
  have h2 : riemannZeta (1 - z) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num [hre])
  have he := neg_logDeriv_riemannZeta_eq hz0 hz1 hg1 hg2 h1 h2
  have hb1 := norm_logDeriv_riemannZeta_le (σ := 3 / 2) (by norm_num) (s := 1 - z)
    (by norm_num [hre])
  have hb2 := norm_digammaPair_le (z := z) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    (by linarith [abs_re_le_norm z, show |z.re| = 1 / 2 by rw [hre]; norm_num])
    (by linarith [abs_re_le_norm (1 - z), show |(1 - z).re| = 3 / 2 by norm_num [hre]])
  rw [him] at hb2
  have hl := log_one_add_sq_div_le t
  have hpi : ‖(Real.log Real.pi : ℂ)‖ = Real.log Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by
      linarith [Real.pi_gt_three]))]
  rw [← norm_neg, he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [hpi]
  unfold logDerivLeftConstant
  linarith

end B0095
