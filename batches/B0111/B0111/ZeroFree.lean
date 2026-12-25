module

public import B0111.CentralLogarithm
public import B0111.MellinContinuation
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section

namespace B0111

open Complex Filter Topology Asymptotics Set

variable {d : ℕ}

def localRemainder (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  localLogarithm (matrixEigenvalues M p) p s - (∑ j, matrixEigenvalues M p j) * (p : ℂ) ^ (-s)

def remainderSum (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, localRemainder M p s

theorem differentiableAt_localRemainder (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) (p : Nat.Primes) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (localRemainder M p) s := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hcpow : DifferentiableAt ℂ (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  have hlog : ∀ j, DifferentiableAt ℂ
      (fun z : ℂ => -log (1 - matrixEigenvalues M p j * ((p : ℕ) : ℂ) ^ (-z))) s := fun j => by
    refine (((differentiableAt_const _).sub ((differentiableAt_const _).mul hcpow)).clog ?_).neg
    rw [mem_slitPlane_iff]
    left
    show 0 < (1 - matrixEigenvalues M p j * ((p : ℕ) : ℂ) ^ (-s)).re
    have hlt : ‖matrixEigenvalues M p j * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      refine (norm_mul_cpow_le (norm_eigenvalues_le M hM p.prop j) p.prop s).trans_lt ?_
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    have hre := Complex.re_le_norm (matrixEigenvalues M p j * ((p : ℕ) : ℂ) ^ (-s))
    rw [Complex.sub_re, Complex.one_re]
    linarith
  unfold localRemainder localLogarithm
  exact (DifferentiableAt.fun_sum fun j _ => hlog j).sub ((differentiableAt_const _).mul hcpow)

theorem differentiableOn_remainderSum (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    DifferentiableOn ℂ (remainderSum M) {s | 1 / 2 < s.re} := by
  intro s hs
  set σ : ℝ := (1 / 2 + s.re) / 2 with hσ
  have hσ1 : 1 / 2 < σ := by simp only [mem_ofPred_eq] at hs; linarith
  have hσ2 : σ < s.re := by simp only [mem_ofPred_eq] at hs; linarith
  have hV : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const continuous_re
  have hD : DifferentiableOn ℂ (remainderSum M) {z : ℂ | σ < z.re} := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun p : Nat.Primes => 2 * d * (p : ℝ) ^ (-(2 * σ))) ?_
      (fun p z hz => (differentiableAt_localRemainder M hM p
        (by simp only [mem_ofPred_eq] at hz; linarith)).differentiableWithinAt) hV ?_
    · exact (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
    · intro p z hz
      simp only [mem_ofPred_eq] at hz
      have h := norm_localLogarithm_sub_le (fun j => norm_eigenvalues_le M hM p.prop j) p.prop
        (s := z) (by linarith)
      refine h.trans ?_
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_lt.le
      have h1 : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h2 : ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring
      have h3 : ((p : ℝ) ^ (-z.re)) ^ 2 ≤ ((p : ℝ) ^ (-σ)) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 2
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact (hD.differentiableAt (hV.mem_nhds hσ2)).differentiableWithinAt

theorem summable_trace (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => (∑ j, matrixEigenvalues M p j) * ((p : ℕ) : ℂ) ^ (-s) := by
  refine Summable.of_norm_bounded (g := fun p : Nat.Primes => (d : ℝ) * (p : ℝ) ^ (-s.re))
    ((Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _) fun p => ?_
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    norm_eigenvalues_le M hM p.prop j

theorem summable_localRemainder (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => localRemainder M p s := by
  have h : Summable fun p : Nat.Primes => localLogarithm (matrixEigenvalues M p) p s := by
    unfold localLogarithm
    exact summable_sum fun j _ => summable_log_one_sub (c := fun p => matrixEigenvalues M p j)
      (fun p hp => norm_eigenvalues_le M hM hp j) hs
  exact h.sub (summable_trace M hM hs)

theorem LSeries_primeTraceSeq (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (s : ℂ) :
    LSeries (primeTraceSeq M) (s - 1 / 2) =
      ∑' p : Nat.Primes, (∑ j, matrixEigenvalues M p j) * ((p : ℕ) : ℂ) ^ (-s) := by
  rw [LSeries]
  have hsupp : Function.support (LSeries.term (primeTraceSeq M) (s - 1 / 2)) ⊆
      {p : ℕ | p.Prime} := by
    intro n hn
    by_contra hp
    simp only [Set.mem_ofPred_eq] at hp
    apply hn
    rw [LSeries.term_def]
    split_ifs
    · rfl
    · simp [primeTraceSeq, hp]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.prop
  rw [LSeries.term_of_ne_zero hp.ne_zero, primeTraceSeq,
    ite_eq_left_of_eq_true _ _ (eq_true hp),
    mul_div_assoc]
  congr 1
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← Complex.cpow_sub _ _ hp0]
  congr 1
  ring

theorem LSeries_matrixEulerCoeff_eq_exp (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hO : ∀ ε : ℝ, 0 < ε → (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k) =O[atTop]
      fun n => (n : ℝ) ^ ε) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => matrixEulerCoeff M n) s =
      exp (mellinPartialSum (primeTraceSeq M) (s - 1 / 2) + remainderSum M s) := by
  rw [(LSeries_matrixEulerCoeff M hM hs).2]
  congr 1
  rw [← LSeries_eq_mellinPartialSum (primeTraceSeq M) (B := d) (norm_primeTraceSeq_le M hM) hO
    (by rw [Complex.sub_re, half_re]; linarith), LSeries_primeTraceSeq, remainderSum,
    ← (summable_trace M hM hs).tsum_add (summable_localRemainder M hM hs)]
  refine tsum_congr fun p => ?_
  rw [localRemainder]
  ring

theorem ne_zero_of_tendsto_log_cpow_mul_primeCentralPartialProduct :
    ∀ (d : ℕ) (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (g : ℂ → ℂ),
      (∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) →
      DifferentiableOn ℂ g {s | 1 / 2 < s.re} →
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => matrixEulerCoeff M n) s (g s)) →
      ∀ r C : ℂ, C ≠ 0 →
        Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r * primeCentralPartialProduct M x) atTop
          (𝓝 C) →
        ∀ s : ℂ, 1 / 2 < s.re → g s ≠ 0 := by
  intro d M g hM hg hgs r C hC hlim s hs
  have hO : ∀ ε : ℝ, 0 < ε → (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k) =O[atTop]
      fun n => (n : ℝ) ^ ε := fun ε hε => isBigO_sum_primeTraceSeq M hM hC hlim hε
  set U : Set ℂ := {s | 1 / 2 < s.re} with hUdef
  set E : ℂ → ℂ := fun s => exp (mellinPartialSum (primeTraceSeq M) (s - 1 / 2) +
    remainderSum M s) with hEdef
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hE : DifferentiableOn ℂ E U := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun s => mellinPartialSum (primeTraceSeq M) (s - 1 / 2)) z :=
      (differentiableAt_mellinPartialSum _ hO (w := z - 1 / 2) (by
        simp only [hUdef, mem_ofPred_eq] at hz
        rw [Complex.sub_re, half_re]
        linarith)).comp z (differentiableAt_id.sub_const _)
    have h2 : DifferentiableAt ℂ (remainderSum M) z :=
      (differentiableOn_remainderSum M hM).differentiableAt (hU.mem_nhds hz)
    exact (h1.add h2).cexp.differentiableWithinAt
  have hV : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : (2 : ℂ) ∈ U := by
    show (1 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have heq : g =ᶠ[𝓝 2] E := by
    filter_upwards [hV.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    rw [← (hgs z hz).LSeries_eq, hEdef]
    exact LSeries_matrixEulerCoeff_eq_exp M hM hO hz
  have hEq := (hg.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd hU)
    (convex_halfSpace_re_gt (r := 1 / 2)).isPreconnected h2 heq
  rw [hEq hs]
  exact Complex.exp_ne_zero _

end B0111
