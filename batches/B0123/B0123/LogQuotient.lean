module

public import B0123.DirichletCoefficients
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology B0072

variable {a b : ArithmeticFunction ℂ}

theorem primeDiscrepancy_eq_sum (x : ℝ) : primeDiscrepancy a b x =
    ∑ n ∈ Finset.Iic ⌊x⌋₊, if n.Prime then ‖a n - b n‖ / Real.sqrt n else 0 := by
  rw [primeDiscrepancy, Finset.sum_filter]

theorem summable_norm_sub_mul_rpow
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable fun p : Nat.Primes => ‖a p - b p‖ * (p : ℝ) ^ (-σ) := by
  set δ := σ - 1 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hH ε hε0
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl
    have h0 : 0 ≤ primeDiscrepancy a b 1 := Finset.sum_nonneg fun _ _ => by positivity
    simpa using h0.trans h
  set d : ℕ → ℝ := fun n => if n.Prime then ‖a n - b n‖ / Real.sqrt n else 0 with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => by
    simp only [hd]
    split_ifs <;> positivity
  set f : ℕ → ℝ := fun n => d n * (n : ℝ) ^ (-δ) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (hd0 n) (by positivity)
  set r := (2 : ℝ) ^ (ε - δ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hM : ∀ N : ℕ, ∑ n ∈ Finset.Iic N, d n = primeDiscrepancy a b N := fun N => by
    rw [primeDiscrepancy_eq_sum, Nat.floor_natCast]
  have hdyad : ∀ K : ℕ, ∑ n ∈ Finset.range (2 ^ K + 1), f n ≤
      C * 2 ^ ε * ∑ k ∈ Finset.range K, r ^ k := by
    intro K
    induction K with
    | zero =>
      simp [hf, hd, Finset.sum_range_succ, Nat.not_prime_zero, Nat.not_prime_one]
    | succ K ih =>
      have hle : 2 ^ K + 1 ≤ 2 ^ (K + 1) + 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ K)
        omega
      rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ (fun k => r ^ k) K, mul_add]
      refine add_le_add ih ?_
      have hblock : ∀ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1),
          f n ≤ d n * ((2 : ℝ) ^ (-δ)) ^ K := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        apply mul_le_mul_of_nonneg_left _ (hd0 n)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        have : (2 ^ K : ℕ) ≤ n := by omega
        exact_mod_cast this
      calc ∑ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), f n
          ≤ ∑ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), d n * ((2 : ℝ) ^ (-δ)) ^ K :=
            Finset.sum_le_sum hblock
        _ = (∑ n ∈ Finset.Ico (2 ^ K + 1) (2 ^ (K + 1) + 1), d n) * ((2 : ℝ) ^ (-δ)) ^ K := by
            rw [Finset.sum_mul]
        _ ≤ (∑ n ∈ Finset.Iic (2 ^ (K + 1)), d n) * ((2 : ℝ) ^ (-δ)) ^ K := by
            gcongr
            intro n hn
            rw [Finset.mem_Ico] at hn
            rw [Finset.mem_Iic]
            omega
        _ ≤ C * ((2 : ℝ) ^ (K + 1)) ^ ε * ((2 : ℝ) ^ (-δ)) ^ K := by
            gcongr
            rw [hM]
            have := hC ((2 ^ (K + 1) : ℕ) : ℝ) (by exact_mod_cast Nat.one_le_two_pow)
            simpa using this
        _ = C * 2 ^ ε * r ^ K := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num),
              mul_assoc, ← Real.rpow_add (by norm_num)]
            push_cast
            ring_nf
  have hgeo : ∀ K : ℕ, ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := fun K => by
    rw [← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun k _ => by positivity
  have hsum : Summable f := by
    refine summable_of_sum_range_le hf0 (c := C * 2 ^ ε * (1 - r)⁻¹) fun N => ?_
    have hN : N ≤ 2 ^ N + 1 := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    calc ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range (2 ^ N + 1), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
            fun n _ _ => hf0 n
      _ ≤ C * 2 ^ ε * ∑ k ∈ Finset.range N, r ^ k := hdyad N
      _ ≤ C * 2 ^ ε * (1 - r)⁻¹ := by gcongr; exact hgeo N
  refine (hsum.comp_injective Subtype.val_injective).congr fun p => ?_
  have hp := p.2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Function.comp_apply, hf, hd, hp, ↓reduceIte]
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hp0.le, mul_assoc,
    ← Real.rpow_add hp0, hδ]
  ring_nf

def logQuotient (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (s : ℂ) : ℂ :=
  ∑' i : Nat.Primes × ℕ, Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) s i

def logQuotientMajorant (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (σ : ℝ)
    (i : Nat.Primes × ℕ) : ℝ :=
  (if i.2 = 0 then ‖a i.1 - b i.1‖ * (i.1 : ℝ) ^ (-σ) else 0) +
    (if 2 ≤ i.2 + 1 then ‖Ea.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-σ)) ^ (i.2 + 1) else 0) +
    (if 2 ≤ i.2 + 1 then ‖Eb.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-σ)) ^ (i.2 + 1) else 0)

variable (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)

theorem norm_logTerm_le {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) (i : Nat.Primes × ℕ) :
    ‖Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) s i‖ ≤
      logQuotientMajorant Ea Eb σ i := by
  obtain ⟨⟨p, hp⟩, j⟩ := i
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpow : ‖((p : ℂ) ^ (-s)) ^ (j + 1)‖ ≤ ((p : ℝ) ^ (-σ)) ^ (j + 1) := by
    rw [norm_pow, Selberg.prime_power_norm hp]
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) _
  simp only [Selberg.logTerm, logQuotientMajorant, norm_mul]
  rcases j with _ | j
  · simp only [zero_add, ↓reduceIte, Nat.not_ofNat_le_one, add_zero,
      pow_one] at hpow ⊢
    rw [Ea.coeff_one p hp, Eb.coeff_one p hp]
    gcongr
  · have h2 : 2 ≤ j + 1 + 1 := by omega
    simp only [h2, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
    calc ‖Ea.coeff p (j + 1 + 1) - Eb.coeff p (j + 1 + 1)‖ * ‖((p : ℂ) ^ (-s)) ^ (j + 1 + 1)‖
        ≤ (‖Ea.coeff p (j + 1 + 1)‖ + ‖Eb.coeff p (j + 1 + 1)‖) *
            ((p : ℝ) ^ (-σ)) ^ (j + 1 + 1) := by
          gcongr
          exact norm_sub_le _ _
      _ = _ := by ring

theorem summable_logQuotientMajorant (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {σ : ℝ} (hσ : 1 / 2 < σ) : Summable (logQuotientMajorant Ea Eb σ) := by
  have h0 := summable_norm_sub_mul_rpow hH hσ
  have h1 : Summable fun i : Nat.Primes × ℕ =>
      if i.2 = 0 then ‖a i.1 - b i.1‖ * (i.1 : ℝ) ^ (-σ) else 0 := by
    have hg : Summable fun j : ℕ => if j = 0 then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun j hj => by
        simp only [Finset.mem_singleton] at hj
        simp [hj]
    have := summable_mul_of_summable_norm (f := fun p : Nat.Primes => ‖a p - b p‖ * (p : ℝ) ^ (-σ))
      (g := fun j : ℕ => if j = 0 then (1 : ℝ) else 0) (by simpa using h0.abs)
      (by simpa using hg.abs)
    refine this.congr fun i => ?_
    split_ifs <;> simp
  have h2 := Ea.summable_norm_coeff_mul hra ha (k₀ := 2) (σ := σ)
    (by linarith [Ea.θ_lt]) (by norm_num; linarith)
  have h3 := Eb.summable_norm_coeff_mul hrb hb (k₀ := 2) (σ := σ)
    (by linarith [Eb.θ_lt]) (by norm_num; linarith)
  exact (h1.add h2).add h3

theorem differentiableOn_logQuotient (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε) :
    DifferentiableOn ℂ (logQuotient Ea Eb) {s | 1 / 2 < s.re} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  set σ := (1 / 2 + s.re) / 2 with hσ
  have hU : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (logQuotient Ea Eb) {z : ℂ | σ < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_logQuotientMajorant Ea Eb hra hrb ha hb hH (by linarith)) (fun i => ?_) hU
      fun i z hz => norm_logTerm_le Ea Eb (le_of_lt hz) i
    have hp : ((i.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast i.1.2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp)).pow _).const_mul _ |>.differentiableOn
  exact (hd.differentiableAt (hU.mem_nhds (by simp only [Set.mem_ofPred_eq]; linarith)))
    |>.differentiableWithinAt

theorem norm_logQuotient_le (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {σ : ℝ} (hσ : 1 / 2 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖logQuotient Ea Eb s‖ ≤ ∑' i, logQuotientMajorant Ea Eb σ i :=
  tsum_of_norm_bounded (summable_logQuotientMajorant Ea Eb hra hrb ha hb hH hσ).hasSum
    (norm_logTerm_le Ea Eb hs)

theorem lSeries_eq_exp_logQuotient_mul (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (hma : a.IsMultiplicative) (hmb : b.IsMultiplicative) {s : ℂ} (hs : 1 < s.re) :
    LSeries a s = cexp (logQuotient Ea Eb s) * LSeries b s := by
  obtain ⟨hsa, hea⟩ := Ea.lSeries_eq hra hma hs
  obtain ⟨hsb, heb⟩ := Eb.lSeries_eq hrb hmb hs
  have hsplit : logQuotient Ea Eb s =
      (∑' i, Selberg.logTerm Ea.coeff s i) - ∑' i, Selberg.logTerm Eb.coeff s i := by
    rw [← hsa.tsum_sub hsb, logQuotient]
    congr 1
    funext i
    simp only [Selberg.logTerm, sub_mul]
  rw [hea, heb, hsplit, Complex.exp_sub, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem eq_exp_logQuotient_mul (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1) (hma : a.IsMultiplicative) (hmb : b.IsMultiplicative)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {g h : ℂ → ℂ} {m m' : ℕ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hga : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m))
    (hhb : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => b n) s (h s / (s - 1) ^ m'))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    g s * (s - 1) ^ m' = cexp (logQuotient Ea Eb s) * h s * (s - 1) ^ m := by
  set V := {z : ℂ | 1 / 2 < z.re} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_re
  have hVc : IsPreconnected V := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hl := differentiableOn_logQuotient Ea Eb hra hrb ha hb hH
  have hf1 : AnalyticOnNhd ℂ (fun z => g z * (z - 1) ^ m') V :=
    (hg.differentiableOn.mul (by fun_prop)).analyticOnNhd hVo
  have hf2 : AnalyticOnNhd ℂ (fun z => cexp (logQuotient Ea Eb z) * h z * (z - 1) ^ m) V :=
    ((hl.cexp.mul hh.differentiableOn).mul (by fun_prop)).analyticOnNhd hVo
  have h2 : (2 : ℂ) ∈ V := by simp [hV]; norm_num
  have hev : (fun z => g z * (z - 1) ^ m') =ᶠ[𝓝 2]
      fun z => cexp (logQuotient Ea Eb z) * h z * (z - 1) ^ m := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    change 1 < z.re at hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => by rw [e, one_re] at hz; exact lt_irrefl _ hz
    have e1 := (hga z hz).LSeries_eq
    have e2 := (hhb z hz).LSeries_eq
    have e3 := lSeries_eq_exp_logQuotient_mul Ea Eb hra hrb hma hmb hz
    rw [e1, e2] at e3
    field_simp at e3
    linear_combination e3
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hVc h2 hev hs

end B0123
