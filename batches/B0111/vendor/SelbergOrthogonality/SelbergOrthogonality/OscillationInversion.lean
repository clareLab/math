module

public import SelbergOrthogonality.OscillationEstimate
public import SelbergOrthogonality.OscillationMellinWindow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import SelbergOrthogonality.OscillationContour
public import Mathlib.Analysis.MellinInversion

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set Finset
open scoped Topology

namespace Selberg

private theorem norm_term_vertical (a : Coeff) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a (line σ t) n‖ = ‖LSeries.term a σ n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, line_re, Complex.ofReal_re]

theorem coefficient_mellin_inversion {a : Coeff} {f : ℝ → ℂ} {F : ℂ → ℂ} {σ : ℝ}
    (hf : ∀ x : ℝ, 0 < x → ContinuousAt f x) (hc : MellinConvergent f σ)
    (hm : Complex.VerticalIntegrable (mellin f) σ)
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) :
    (∑' n : ℕ, a n * f n) = ((1 / (2*π) : ℝ) : ℂ) *
      ∫ t : ℝ, F (line σ t) * mellin f (line σ t) := by
  let M (t : ℝ) := mellin f (line σ t)
  have hMi : Integrable M := hm
  let U (n : ℕ) (t : ℝ) := LSeries.term a (line σ t) n * M t
  have hU (n : ℕ) (t : ℝ) :
      U n t = a n * (((n : ℕ) : ℂ)^(-(line σ t))) * M t := by
    unfold U
    rw [LSeries.term_def₀ (show a 0 = 0 from ArithmeticFunction.map_zero)]
  have hnorm (n : ℕ) (t : ℝ) : ‖U n t‖ = ‖LSeries.term a σ n‖ * ‖M t‖ := by
    unfold U
    rw [norm_mul, norm_term_vertical]
  have hi (n : ℕ) : Integrable (U n) := by
    have hpow : AEStronglyMeasurable (fun t : ℝ => (n : ℂ) ^ (-line σ t)) volume := by
      apply Measurable.aestronglyMeasurable
      exact measurable_const.pow (by unfold line; fun_prop)
    apply (hMi.norm.const_mul ‖LSeries.term a σ n‖).mono' ?_
      (Eventually.of_forall fun t => (hnorm n t).le)
    change AEStronglyMeasurable (fun t => U n t) volume
    rw [funext (hU n)]
    exact (hpow.const_mul _).mul hMi.aestronglyMeasurable
  have hsum : Summable (fun n => ∫ t : ℝ, ‖U n t‖) := by
    have hterm : Summable (fun n => ‖LSeries.term a σ n‖) := by
      have h := (hs 0).summable.norm
      simpa only [line, Complex.ofReal_zero, zero_mul, add_zero] using h
    simp_rw [hnorm, integral_const_mul]
    exact hterm.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hi hsum
  have htsum (t : ℝ) : (∑' n : ℕ, U n t) = F (line σ t) * M t := by
    exact (HasSum.mul_right (M t) (hs t)).tsum_eq
  simp_rw [htsum] at hswap
  have hinv (n : ℕ) : a n * f n = ((1 / (2*π) : ℝ) : ℂ) * ∫ t : ℝ, U n t := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [U, ArithmeticFunction.map_zero]
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_mellin_eq σ f hn₀ hc hm (hf n hn₀)]
    unfold mellinInv
    simp_rw [hU, mul_assoc, integral_const_mul]
    simp only [Complex.real_smul, smul_eq_mul, line, M]
    push_cast
    ring
  simp_rw [hinv, tsum_mul_left, hswap]
  rfl

private theorem mellin_compact_bigO_top {f : ℝ → ℂ} {a b u : ℝ}
    (hsupp : Function.support f ⊆ Icc a b) :
    f =O[atTop] (fun x : ℝ => x^(-u)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [eventually_gt_atTop b] with x hx
  rw [show f x = 0 from Function.notMem_support.mp (fun h => (hsupp h).2.not_gt hx), norm_zero, zero_mul]

private theorem mellin_compact_bigO_zero {f : ℝ → ℂ} {a b u : ℝ} (ha : 0 < a)
    (hsupp : Function.support f ⊆ Icc a b) :
    f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x^(-u)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [(gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx
  rw [show f x = 0 from Function.notMem_support.mp (fun h => (hsupp h).1.not_gt hx), norm_zero, zero_mul]

theorem mellin_compact_convergent {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support f ⊆ Icc a b) (s : ℂ) :
    MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow (hf.locallyIntegrable.locallyIntegrableOn _)
    (mellin_compact_bigO_top (u := s.re+1) hsupp) (by linarith)
    (mellin_compact_bigO_zero (u := s.re-1) ha hsupp) (by linarith)

theorem mellin_compact_differentiable {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support f ⊆ Icc a b) :
    Differentiable ℂ (mellin f) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow (hf.locallyIntegrable.locallyIntegrableOn _)
    (mellin_compact_bigO_top (u := s.re+1) hsupp) (by linarith)
    (mellin_compact_bigO_zero (u := s.re-1) ha hsupp) (by linarith)

theorem mellin_compact_finiteOrder {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support f ⊆ Icc a b) : FiniteOrder (mellin f) := by
  let D := |log a| + |log b|
  let I := ∫ x in Icc a b, ‖f x‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨|I| + 1 + D, by positivity, 1, fun s => ?_⟩
  have hnorm (x : ℝ) (hx : x ∈ Icc a b) : ‖(x : ℂ)^(s - 1)‖ ≤ exp (D*(1+‖s‖)) := by
    have hx₀ := ha.trans_le hx.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀, rpow_def_of_pos hx₀, exp_le_exp]
    have hlog : |log x| ≤ D := by
      dsimp [D]
      have h₁ := log_le_log ha hx.1
      have h₂ := log_le_log hx₀ hx.2
      exact abs_le.mpr ⟨by linarith [neg_abs_le (log a), abs_nonneg (log b)],
        by linarith [le_abs_self (log b), abs_nonneg (log a)]⟩
    have hs : |(s - 1).re| ≤ 1+‖s‖ := by
      rw [Complex.sub_re, Complex.one_re]
      exact (abs_sub _ _).trans (by
        rw [abs_one, add_comm]; exact add_le_add_right (Complex.abs_re_le_norm s) _)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hlog hs (abs_nonneg _) hD)
  have hrestrict : mellin f s = ∫ x in Icc a b, (x : ℂ)^(s-1) • f x := by
    unfold mellin
    have h1 : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
    rw [← Measure.restrict_restrict_of_subset h1]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [Function.notMem_support.mp (fun h => hx (hsupp h))])).symm
  have hi : IntegrableOn (fun x : ℝ => (x : ℂ)^(s-1) • f x) (Icc a b) :=
    (mellin_compact_convergent hf ha hsupp s).mono_set (fun x hx => ha.trans_le hx.1)
  have hh : ‖mellin f s‖ ≤ exp (D*(1+‖s‖)) * I := by
    rw [hrestrict, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm
      ((hf.norm.continuousOn.integrableOn_compact isCompact_Icc).const_mul _) ?_)
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hnorm x hx) (norm_nonneg _)
  have hI : I ≤ exp ((|I|+1)*(1+‖s‖)) := (le_abs_self I).trans (by
    linarith [add_one_le_exp ((|I|+1)*(1+‖s‖)), mul_nonneg (show 0 ≤ |I|+1 by positivity)
      (norm_nonneg s)])
  refine hh.trans ((mul_le_mul_of_nonneg_left hI (exp_pos _).le).trans_eq ?_)
  rw [← exp_add, pow_one]
  congr 1
  ring

end Selberg
