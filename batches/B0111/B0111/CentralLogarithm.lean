module

public import B0111.MatrixEuler
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

noncomputable section

namespace B0111

open Complex Filter Topology Asymptotics

variable {d : ℕ}

theorem half_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num

theorem rpow_neg_le_three_quarters {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
  refine (rpow_neg_le_of_prime hp (by linarith)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show -σ ≤ -(1 / 2) by linarith)).trans ?_
  have h : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-(1 / 2 : ℝ))]

theorem norm_neg_log_one_sub_sub_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    ‖-log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have e : -log (1 - z) - z = -(log (1 - z) + z) := by ring
  rw [e, norm_neg]
  refine h.trans ?_
  have h1 : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  linarith

theorem norm_neg_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) : ‖-log (1 - z)‖ ≤ 3 * ‖z‖ := by
  have h := norm_neg_log_one_sub_sub_le hz
  have h1 : ‖-log (1 - z)‖ ≤ ‖-log (1 - z) - z‖ + ‖z‖ := by
    simpa using norm_add_le (-log (1 - z) - z) z
  nlinarith [norm_nonneg z]

theorem norm_eigenvalue_mul_le {μ : ℂ} (hμ : ‖μ‖ ≤ 1) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : ‖μ * (p : ℂ) ^ (-s)‖ ≤ 3 / 4 :=
  (norm_mul_cpow_le hμ hp s).trans (rpow_neg_le_three_quarters hp hs)

theorem norm_localLogarithm_sub_le {μ : Fin d → ℂ} (hμ : ∀ j, ‖μ j‖ ≤ 1) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖localLogarithm μ p s - (∑ j, μ j) * (p : ℂ) ^ (-s)‖ ≤ 2 * d * ((p : ℝ) ^ (-s.re)) ^ 2 := by
  rw [localLogarithm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j, ‖-log (1 - μ j * (p : ℂ) ^ (-s)) - μ j * (p : ℂ) ^ (-s)‖ ≤
      2 * ((p : ℝ) ^ (-s.re)) ^ 2 := fun j => by
    refine (norm_neg_log_one_sub_sub_le (norm_eigenvalue_mul_le (hμ j) hp hs)).trans ?_
    have h1 := norm_mul_cpow_le (hμ j) hp s
    have h2 := pow_le_pow_left₀ (norm_nonneg (μ j * (p : ℂ) ^ (-s))) h1 2
    linarith
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem norm_localLogarithm_le {μ : Fin d → ℂ} (hμ : ∀ j, ‖μ j‖ ≤ 1) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖localLogarithm μ p s‖ ≤ 3 * d * (p : ℝ) ^ (-s.re) := by
  rw [localLogarithm]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j, ‖-log (1 - μ j * (p : ℂ) ^ (-s))‖ ≤ 3 * (p : ℝ) ^ (-s.re) := fun j =>
    (norm_neg_log_one_sub_le (norm_eigenvalue_mul_le (hμ j) hp hs)).trans
      (by nlinarith [norm_mul_cpow_le (hμ j) hp s])
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem norm_eigenvalues_le (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {p : ℕ} (hp : p.Prime)
    (j : Fin d) : ‖matrixEigenvalues M p j‖ ≤ 1 :=
  (norm_eq_one_of_charpoly_eq_prod (hM p hp) (charpoly_eq_prod_eigenvalues M p) j).le

theorem inv_det_eq_exp_localLogarithm (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    (Matrix.det (1 - ((p : ℂ) ^ (-s)) • M p))⁻¹ =
      exp (localLogarithm (matrixEigenvalues M p) p s) := by
  rw [det_one_sub_smul_eq_prod (charpoly_eq_prod_eigenvalues M p), localLogarithm,
    Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hlt : ‖matrixEigenvalues M p j * (p : ℂ) ^ (-s)‖ < 1 := by
    refine (norm_mul_cpow_le (norm_eigenvalues_le M hM hp j) hp s).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hne : 1 - matrixEigenvalues M p j * (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  rw [Complex.exp_neg, Complex.exp_log hne, mul_comm (matrixEigenvalues M p j)]

def centralLogSum (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (n + 1),
    if p.Prime then localLogarithm (matrixEigenvalues M p) p (1 / 2) else 0

theorem primeCentralPartialProduct_natCast (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) :
    primeCentralPartialProduct M n = exp (centralLogSum M n) := by
  have hI : Finset.Iic n = Finset.range (n + 1) := by
    ext k
    simp
  rw [primeCentralPartialProduct, Nat.floor_natCast, centralLogSum, ← Finset.sum_filter,
    Complex.exp_sum, hI]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact inv_det_eq_exp_localLogarithm M hM (Finset.mem_filter.mp hp).2 (by norm_num)

theorem exists_tendsto_of_tendsto_exp {u : ℕ → ℂ} {C : ℂ} (hC : C ≠ 0)
    (hu : Tendsto (fun n => exp (u n)) atTop (𝓝 C))
    (hd : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) : ∃ L, Tendsto u atTop (𝓝 L) := by
  set v : ℕ → ℂ := fun n => u n - log C with hvdef
  have hv : Tendsto (fun n => exp (v n)) atTop (𝓝 1) := by
    have e : (fun n => exp (v n)) = fun n => exp (u n) / C := by
      funext n
      simp only [hvdef, Complex.exp_sub, Complex.exp_log hC]
    rw [e]
    simpa [hC] using hu.div_const C
  have hw : Tendsto (fun n => log (exp (v n))) atTop (𝓝 0) := by
    have h := (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hv
    rw [Complex.log_one] at h
    exact h
  have hk : ∀ n, ∃ k : ℤ, v n - log (exp (v n)) = k * (2 * Real.pi * I) := fun n => by
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  choose k hk using hk
  have hdk : Tendsto (fun n => ((k (n + 1) - k n : ℤ) : ℂ) * (2 * Real.pi * I)) atTop (𝓝 0) := by
    have e : (fun n => ((k (n + 1) - k n : ℤ) : ℂ) * (2 * Real.pi * I)) =
        fun n => (u (n + 1) - u n) - (log (exp (v (n + 1))) - log (exp (v n))) := by
      funext n
      push_cast
      rw [sub_mul, ← hk, ← hk]
      simp only [hvdef]
      ring
    rw [e]
    simpa using hd.sub ((hw.comp (tendsto_add_atTop_nat 1)).sub hw)
  have h2 : (0 : ℝ) < ‖(2 * Real.pi * I : ℂ)‖ := by
    rw [norm_pos_iff]
    simp
  have hev : ∀ᶠ n in atTop, k (n + 1) = k n := by
    have h := hdk.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ‖(2 * Real.pi * I : ℂ)‖ by
      simpa using h2))
    filter_upwards [h] with n hn
    rw [norm_mul] at hn
    have hlt := (mul_lt_iff_lt_one_left h2).mp hn
    have hc : ((k (n + 1) - k n : ℤ) : ℂ) = (((k (n + 1) - k n : ℤ) : ℝ) : ℂ) :=
      (Complex.ofReal_intCast _).symm
    rw [hc, Complex.norm_real, Real.norm_eq_abs] at hlt
    have hlt' : |k (n + 1) - k n| < 1 := by exact_mod_cast hlt
    have := abs_lt.mp hlt'
    omega
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hconst : ∀ n ≥ N, k n = k N := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hN n hn, ih]
  refine ⟨log C + k N * (2 * Real.pi * I), ?_⟩
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => log C) atTop (𝓝 (log C))).add
    (hw.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (k N : ℂ) * (2 * Real.pi * I)) atTop
      (𝓝 ((k N : ℂ) * (2 * Real.pi * I)))))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← hconst n hn, ← hk n]
  simp only [hvdef]
  ring

theorem log_log_succ_sub_le {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Real.log (Real.log (n + 1)) - Real.log (Real.log n) ∧
      Real.log (Real.log (n + 1)) - Real.log (Real.log n) ≤ 1 / n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog2 : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
  have hA : 0 < Real.log (n + 1) := by linarith
  have hB : 0 < Real.log n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hB hlog2), ?_⟩
  rw [← Real.log_div hA.ne' hB.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hA hB)).trans ?_
  rw [div_sub_one hB.ne', div_le_div_iff₀ hB (by linarith)]
  have h3 : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0]
    refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) (by linarith))).trans
      (le_of_eq ?_)
    rw [div_sub_one hn0, add_sub_cancel_left]
  rw [le_div_iff₀ (by linarith)] at h3
  linarith

theorem tendsto_log_log_succ_sub :
    Tendsto (fun n : ℕ => Real.log (Real.log (n + 1)) - Real.log (Real.log n)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (log_log_succ_sub_le hn).1
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (log_log_succ_sub_le hn).2

theorem centralLogSum_succ (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    centralLogSum M (n + 1) - centralLogSum M n =
      if (n + 1).Prime then localLogarithm (matrixEigenvalues M (n + 1)) (n + 1) (1 / 2)
      else 0 := by
  rw [centralLogSum, Finset.sum_range_succ, centralLogSum]
  ring

theorem tendsto_centralLogSum_succ (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    Tendsto (fun n => centralLogSum M (n + 1) - centralLogSum M n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 3 * d * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using h.const_mul (3 * d : ℝ)
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [centralLogSum_succ]
  split_ifs with hp
  · have h := norm_localLogarithm_le (fun j => norm_eigenvalues_le M hM hp j) hp
      (s := 1 / 2) (by norm_num)
    rw [half_re] at h
    exact h
  · rw [norm_zero]
    positivity

def primeTraceSeq (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : ℂ :=
  if n.Prime then (∑ j, matrixEigenvalues M n j) * (n : ℂ) ^ (-(1 / 2 : ℂ)) else 0

theorem norm_primeTraceSeq_le (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) :
    ‖primeTraceSeq M n‖ ≤ d * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [primeTraceSeq]
  split_ifs with hp
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
    have h : ‖∑ j, matrixEigenvalues M n j‖ ≤ d := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => norm_eigenvalues_le M hM hp j
    have h2 : ((-(1 / 2 : ℂ)).re) = -(1 / 2 : ℝ) := by rw [Complex.neg_re, half_re]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [norm_zero]
    positivity

theorem sum_Icc_eq_sum_range {f : ℕ → ℂ} (hf : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), hf, zero_add]
  rfl

theorem norm_centralLogSum_sub_le (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) :
    ‖centralLogSum M n - ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k‖ ≤
      2 * d * (1 + Real.log n) := by
  rw [sum_Icc_eq_sum_range (by simp [primeTraceSeq, Nat.not_prime_zero]), centralLogSum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖(if k.Prime then localLogarithm (matrixEigenvalues M k) k (1 / 2) else 0) -
        primeTraceSeq M k‖
        ≤ 2 * d * (k : ℝ)⁻¹ := fun k _ => by
    rw [primeTraceSeq]
    split_ifs with hp
    · have h := norm_localLogarithm_sub_le (fun j => norm_eigenvalues_le M hM hp j) hp
        (s := 1 / 2) (by norm_num)
      have e : ((k : ℝ) ^ (-((1 / 2 : ℂ)).re)) ^ 2 = (k : ℝ)⁻¹ := by
        rw [half_re, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num [Real.rpow_neg_one]
      rw [e] at h
      exact h
    · rw [sub_self, norm_zero]
      positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh : ∑ k ∈ Finset.range (n + 1), (k : ℝ)⁻¹ = harmonic n := by
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp
  rw [hh]
  exact harmonic_le_one_add_log n

theorem isBigO_one_add_log_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => 1 + Real.log n) =O[atTop] fun n => (n : ℝ) ^ ε := by
  have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ε := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have h2 := ((isLittleO_log_rpow_atTop hε).comp_tendsto
    tendsto_natCast_atTop_atTop).isBigO
  exact h1.add h2

theorem isBigO_sum_primeTraceSeq (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {r C : ℂ} (hC : C ≠ 0)
    (hlim : Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r * primeCentralPartialProduct M x)
      atTop (𝓝 C)) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k) =O[atTop]
      fun n => (n : ℝ) ^ ε := by
  have hexp : ∀ n : ℕ, 2 ≤ n → exp (log (Real.log n : ℂ) * r + centralLogSum M n) =
      (Real.log n : ℂ) ^ r * primeCentralPartialProduct M n := fun n hn => by
    have hlog : (Real.log n : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    rw [Complex.exp_add, Complex.cpow_def_of_ne_zero hlog,
      primeCentralPartialProduct_natCast M hM]
  have hu : Tendsto (fun n : ℕ => exp (log (Real.log n : ℂ) * r + centralLogSum M n)) atTop
      (𝓝 C) := by
    refine (hlim.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (hexp n hn).symm
  have hll : Tendsto (fun n : ℕ => log (Real.log (n + 1 : ℕ) : ℂ) - log (Real.log n : ℂ))
      atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_log_log_succ_sub
    rw [Complex.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast (by omega))
    rw [← Complex.ofReal_log h1, ← Complex.ofReal_log h2, Function.comp_apply,
      Complex.ofReal_sub]
    norm_num
  have hd : Tendsto (fun n : ℕ => (log (Real.log (n + 1 : ℕ) : ℂ) * r +
      centralLogSum M (n + 1)) - (log (Real.log n : ℂ) * r + centralLogSum M n)) atTop
      (𝓝 0) := by
    have h := (hll.mul_const r).add (tendsto_centralLogSum_succ M hM)
    rw [zero_mul, zero_add] at h
    refine Tendsto.congr (fun n => ?_) h
    ring
  obtain ⟨L, hL⟩ := exists_tendsto_of_tendsto_exp
    (u := fun n : ℕ => log (Real.log n : ℂ) * r + centralLogSum M n) hC hu hd
  have hb : ∀ᶠ n : ℕ in atTop, ‖∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k‖ ≤
      (‖L‖ + 1 + ‖r‖ + 2 * d) * (1 + Real.log n) := by
    have hnear := hL.eventually (Metric.closedBall_mem_nhds L one_pos)
    filter_upwards [hnear, eventually_ge_atTop 3] with n hn h3
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hlog1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hll0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlog1
    have hll : Real.log (Real.log n) ≤ Real.log n :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hdist : dist (log (Real.log n : ℂ) * r + centralLogSum M n) L ≤ 1 :=
      Metric.mem_closedBall.mp hn
    rw [dist_eq_norm] at hdist
    have hun : ‖log (Real.log n : ℂ) * r + centralLogSum M n‖ ≤ ‖L‖ + 1 := by
      have h := norm_add_le (log (Real.log n : ℂ) * r + centralLogSum M n - L) L
      rw [sub_add_cancel] at h
      linarith
    have hlogn : ‖log (Real.log n : ℂ) * r‖ ≤ ‖r‖ * Real.log n := by
      rw [norm_mul, ← Complex.ofReal_log (by linarith), Complex.norm_real,
        Real.norm_of_nonneg hll0, mul_comm]
      exact mul_le_mul_of_nonneg_left hll (norm_nonneg r)
    have hS : ‖centralLogSum M n‖ ≤ ‖L‖ + 1 + ‖r‖ * Real.log n := by
      have e : centralLogSum M n = (log (Real.log n : ℂ) * r + centralLogSum M n) -
          log (Real.log n : ℂ) * r := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have hdiff := norm_centralLogSum_sub_le M hM n
    have htri : ‖∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k‖ ≤ ‖centralLogSum M n‖ +
        ‖centralLogSum M n - ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k‖ := by
      have h := norm_sub_le (centralLogSum M n)
        (centralLogSum M n - ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k)
      rwa [sub_sub_cancel] at h
    have hpos : 0 ≤ ‖L‖ + 1 := by positivity
    nlinarith [mul_nonneg hpos (by linarith : (0 : ℝ) ≤ Real.log n), norm_nonneg r]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, primeTraceSeq M k) =O[atTop]
      fun n => 1 + Real.log n := by
    refine IsBigO.of_bound (‖L‖ + 1 + ‖r‖ + 2 * d) ?_
    filter_upwards [hb, eventually_ge_atTop 1] with n hn h1
    have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
    rwa [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + Real.log n by linarith)]
  exact hO.trans (isBigO_one_add_log_rpow hε)

end B0111
