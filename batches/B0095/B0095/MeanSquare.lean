module

public import B0095.ExplicitFormula
public import B0095.PrimeSums
public import B0095.Diagonal

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def meanValueConstant : ℝ := max (Classical.choose Selberg.ShortPrimes.mean_value_theorem) 0

theorem meanValueConstant_nonneg : 0 ≤ meanValueConstant := le_max_right _ _

theorem norm_cpow_neg_mul_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
  simp

def primeTerm (x t : ℝ) (n : ℕ) : ℂ := ((primeWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)

theorem primeTerm_zero (x t : ℝ) : primeTerm x t 0 = 0 := by simp [primeTerm, primeWeight]

theorem norm_primeTerm_le {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    ‖primeTerm x t n‖ ≤ primeWeight x n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeTerm, primeWeight]
  rw [primeTerm, norm_mul, norm_cpow_neg_mul_I hn, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (primeWeight_nonneg x hx n)]

theorem continuous_primeTerm (x : ℝ) (n : ℕ) : Continuous fun t => primeTerm x t n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [primeTerm_zero]
    exact continuous_const
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop)
    (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))

theorem summable_primeWeight {x : ℝ} (hx : 0 < x) : Summable (primeWeight x) := by
  have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := ((3 / 2 : ℝ) : ℂ)) (by simp; norm_num)).norm
  refine (hs.mul_left (x ^ (3 / 2 : ℝ))).of_nonneg_of_le (primeWeight_nonneg x hx) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeWeight]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw : mellinWeight (x / n) ≤ (x / n) ^ (3 / 2 : ℝ) := min_le_right _ _
  rw [LSeries.norm_term_eq, ite_eq_right hn.ne', primeWeight, Real.div_rpow hx.le hn0.le] at *
  simp only [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    ofReal_re]
  have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  calc Λ n * mellinWeight (x / n) ≤ Λ n * (x ^ (3 / 2 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hw hΛ
    _ = x ^ (3 / 2 : ℝ) * (Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by ring

theorem primeSum_eq (x t : ℝ) : primeSum x t = ∑' n : ℕ, primeTerm x t n := rfl

theorem continuous_primeSum {x : ℝ} (hx : 0 < x) : Continuous (primeSum x) := by
  have h : primeSum x = fun t => ∑' n : ℕ, primeTerm x t n := funext (primeSum_eq x)
  rw [h]
  exact continuous_tsum (continuous_primeTerm x) (summable_primeWeight hx)
    fun n t => norm_primeTerm_le hx t n

theorem integral_norm_primeSum_sq_le {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖primeSum x t‖ ^ 2 ≤
      T * ∑' n : ℕ, primeWeight x n ^ 2 +
        meanValueConstant * ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 := by
  have hmv := Classical.choose_spec Selberg.ShortPrimes.mean_value_theorem
  set M := T * ∑' n : ℕ, primeWeight x n ^ 2 +
    meanValueConstant * ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 with hM
  have hb := summable_primeWeight hx
  set B := ∑' n, primeWeight x n with hB
  set r : ℕ → ℝ := fun N => ∑' k, primeWeight x (k + (N + 1)) with hrdef
  have hr0 : ∀ N, 0 ≤ r N := fun N => tsum_nonneg fun k => primeWeight_nonneg x hx _
  have hrlim : Tendsto r atTop (𝓝 0) :=
    (tendsto_sum_nat_add (primeWeight x)).comp (tendsto_add_atTop_nat 1)
  set SN : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.Icc 1 N, primeTerm x t n with hSN
  have hSNb : ∀ N t, ‖SN N t‖ ≤ B := by
    intro N t
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => norm_primeTerm_le hx t n).trans ?_
    exact hb.sum_le_tsum _ fun n _ => primeWeight_nonneg x hx n
  have hdiff : ∀ N t, ‖primeSum x t - SN N t‖ ≤ r N := by
    intro N t
    have hs : Summable fun n => primeTerm x t n :=
      Summable.of_norm_bounded hb fun n => norm_primeTerm_le hx t n
    rw [primeSum_eq, ← hs.sum_add_tsum_nat_add (N + 1)]
    have hr : ∑ n ∈ Finset.range (N + 1), primeTerm x t n = SN N t := by
      simp only [hSN]
      symm
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
      · simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
      · have h0 : n = 0 := by
          simp only [Finset.mem_range] at hn
          simp only [Finset.mem_Icc, not_and, not_le] at hn'
          omega
        rw [h0, primeTerm_zero]
    rw [hr, add_sub_cancel_left]
    have hsN : Summable fun n => primeWeight x (n + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).mpr hb
    have hnN : Summable fun n => ‖primeTerm x t (n + (N + 1))‖ :=
      hsN.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => norm_primeTerm_le hx t _
    exact (norm_tsum_le_tsum_norm hnN).trans
      (Summable.tsum_le_tsum (fun n => norm_primeTerm_le hx t _) hnN hsN)
  have hSNint : ∀ N, ∫ t in (0 : ℝ)..T, ‖SN N t‖ ^ 2 ≤ M := by
    intro N
    have h := hmv N (fun n => ((primeWeight x n : ℝ) : ℂ)) 0 T
    rw [zero_add] at h
    have h1 := (abs_le.mp h).2
    have e1 : ∀ n, ‖((primeWeight x n : ℝ) : ℂ)‖ ^ 2 = primeWeight x n ^ 2 := fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (primeWeight_nonneg x hx n)]
    simp only [e1] at h1
    have hs1 : ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 ≤ ∑' n : ℕ, primeWeight x n ^ 2 :=
      (summable_primeWeight_sq hx).sum_le_tsum _ fun n _ => sq_nonneg _
    have hs2 : ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 * n ≤
        ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 := by
      rw [show ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 * n =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * primeWeight x n ^ 2 from
          Finset.sum_congr rfl fun n _ => mul_comm _ _]
      exact (summable_mul_primeWeight_sq hx).sum_le_tsum _ fun n _ => by positivity
    have hC : Classical.choose Selberg.ShortPrimes.mean_value_theorem ≤ meanValueConstant :=
      le_max_left _ _
    have hsum0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 * n :=
      Finset.sum_nonneg fun n _ => by positivity
    have hstep : Classical.choose Selberg.ShortPrimes.mean_value_theorem *
        ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 * n ≤
        meanValueConstant * ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 := by
      calc _ ≤ meanValueConstant * ∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2 * n :=
            mul_le_mul_of_nonneg_right hC hsum0
        _ ≤ _ := mul_le_mul_of_nonneg_left hs2 meanValueConstant_nonneg
    have hsumT : (∑ n ∈ Finset.Icc 1 N, primeWeight x n ^ 2) * T ≤
        T * ∑' n : ℕ, primeWeight x n ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hs1 hT
    rw [← Finset.sum_mul] at h1
    simp only [hSN, primeTerm] at h1 ⊢
    linarith
  have hcont : Continuous fun t => ‖primeSum x t‖ ^ 2 := (continuous_primeSum hx).norm.pow 2
  have hSNcont : ∀ N, Continuous fun t => ‖SN N t‖ ^ 2 := fun N =>
    (continuous_finsetSum _ fun n _ => continuous_primeTerm x n).norm.pow 2
  have hbound : ∀ N, ∫ t in (0 : ℝ)..T, ‖primeSum x t‖ ^ 2 ≤
      M + T * (2 * r N * B + r N ^ 2) := by
    intro N
    have hpt : ∀ t ∈ Icc (0 : ℝ) T, ‖primeSum x t‖ ^ 2 ≤
        ‖SN N t‖ ^ 2 + (2 * r N * B + r N ^ 2) := by
      intro t _
      have h1 : ‖primeSum x t‖ ≤ ‖SN N t‖ + r N := by
        have := norm_sub_norm_le (primeSum x t) (SN N t)
        linarith [hdiff N t]
      have h2 := hSNb N t
      have h3 := hr0 N
      have h0 : 0 ≤ ‖primeSum x t‖ := norm_nonneg _
      have h4 : 0 ≤ ‖SN N t‖ := norm_nonneg _
      nlinarith
    calc ∫ t in (0 : ℝ)..T, ‖primeSum x t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, (‖SN N t‖ ^ 2 + (2 * r N * B + r N ^ 2)) :=
          intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
            ((show Continuous fun t => ‖SN N t‖ ^ 2 + (2 * r N * B + r N ^ 2) from
              (hSNcont N).add continuous_const).intervalIntegrable _ _) hpt
      _ = (∫ t in (0 : ℝ)..T, ‖SN N t‖ ^ 2) + T * (2 * r N * B + r N ^ 2) := by
          rw [intervalIntegral.integral_add ((hSNcont N).intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ M + T * (2 * r N * B + r N ^ 2) := by linarith [hSNint N]
  have hlim : Tendsto (fun N => M + T * (2 * r N * B + r N ^ 2)) atTop
      (𝓝 (M + T * (2 * 0 * B + 0 ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul hrlim).mul tendsto_const_nhds).add (hrlim.pow 2)))
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

theorem sq_add_le_of_pos (u v : ℝ) {F G : ℝ} (hF : 0 < F) (hG : 0 < G) :
    (u + v) ^ 2 ≤ (1 + G / F) * u ^ 2 + (1 + F / G) * v ^ 2 := by
  have h2 : (1 + G / F) * u ^ 2 + (1 + F / G) * v ^ 2 - (u + v) ^ 2 =
      (G * u - F * v) ^ 2 / (F * G) := by
    field_simp
    ring
  have h1 : 0 ≤ (G * u - F * v) ^ 2 / (F * G) := by positivity
  linarith

theorem integral_norm_add_sq_le {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun t => ‖f t‖ ^ 2) μ) (hg2 : Integrable (fun t => ‖g t‖ ^ 2) μ)
    {F G : ℝ} (hF : 0 < F) (hG : 0 < G) (hfF : ∫ t, ‖f t‖ ^ 2 ∂μ ≤ F ^ 2)
    (hgG : ∫ t, ‖g t‖ ^ 2 ∂μ ≤ G ^ 2) :
    Integrable (fun t => ‖f t + g t‖ ^ 2) μ ∧ ∫ t, ‖f t + g t‖ ^ 2 ∂μ ≤ (F + G) ^ 2 := by
  have hpt : ∀ t, ‖f t + g t‖ ^ 2 ≤ (1 + G / F) * ‖f t‖ ^ 2 + (1 + F / G) * ‖g t‖ ^ 2 := by
    intro t
    have h1 : ‖f t + g t‖ ^ 2 ≤ (‖f t‖ + ‖g t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    exact h1.trans (sq_add_le_of_pos _ _ hF hG)
  have hR : Integrable (fun t => (1 + G / F) * ‖f t‖ ^ 2 + (1 + F / G) * ‖g t‖ ^ 2) μ :=
    (hf2.const_mul _).add (hg2.const_mul _)
  have hI : Integrable (fun t => ‖f t + g t‖ ^ 2) μ := by
    refine hR.mono' ((hf.add hg).norm.pow 2) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt t
  refine ⟨hI, ?_⟩
  have hFG : 0 ≤ 1 + G / F := by positivity
  have hGF : 0 ≤ 1 + F / G := by positivity
  calc ∫ t, ‖f t + g t‖ ^ 2 ∂μ ≤
      ∫ t, ((1 + G / F) * ‖f t‖ ^ 2 + (1 + F / G) * ‖g t‖ ^ 2) ∂μ :=
        integral_mono hI hR hpt
    _ = (1 + G / F) * ∫ t, ‖f t‖ ^ 2 ∂μ + (1 + F / G) * ∫ t, ‖g t‖ ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ (1 + G / F) * F ^ 2 + (1 + F / G) * G ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hfF hFG) (mul_le_mul_of_nonneg_left hgG hGF)
    _ = (F + G) ^ 2 := by
        field_simp
        ring

theorem logDerivLeftConstant_nonneg : 0 ≤ logDerivLeftConstant := by
  unfold logDerivLeftConstant digammaStripConstant
  have h1 := vonMangoldtSum_nonneg (3 / 2)
  have h2 := digammaConstant_nonneg
  have h3 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h4 := Real.pi_pos
  linarith

theorem primeSquareConstant_nonneg : 0 ≤ primeSquareConstant := by
  unfold primeSquareConstant
  have : 0 ≤ ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) := tsum_nonneg fun n => by positivity
  exact le_max_of_le_right (by linarith)

theorem primeMomentConstant_nonneg : 0 ≤ primeMomentConstant := by
  unfold primeMomentConstant
  have : 0 ≤ ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) := tsum_nonneg fun n => by positivity
  exact le_max_of_le_right (by linarith)

def primeSumTerm (x t : ℝ) : ℂ := -(1 / 2) * (x : ℂ) ^ ((-(1 / 2) : ℂ) + t * I) * primeSum x t

def leftPoleTerm (x t : ℝ) : ℂ :=
  (1 / 2) * (x : ℂ) ^ ((-1 : ℂ) + t * I) * (-logDeriv riemannZeta (leftPole t))

theorem continuous_primeSumTerm {x : ℝ} (hx : 0 < x) : Continuous (primeSumTerm x) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  unfold primeSumTerm
  exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx'))).mul
    (continuous_primeSum hx)

theorem continuous_leftPoleTerm {x : ℝ} (hx : 0 < x) : Continuous (leftPoleTerm x) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1 : Continuous fun t : ℝ => (x : ℂ) ^ ((-1 : ℂ) + t * I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hx')
  have hp : Continuous leftPole := by
    unfold leftPole
    fun_prop
  have h2 : Continuous fun t : ℝ => logDeriv riemannZeta (leftPole t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hre : (leftPole t).re = -(1 / 2) := by simp [leftPole]
    have hne1 : leftPole t ≠ 1 := fun h => by
      rw [h, one_re] at hre
      norm_num at hre
    have hz : riemannZeta (leftPole t) ≠ 0 :=
      riemannZeta_ne_zero_of_re_nonpos (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    exact ContinuousAt.comp (g := logDeriv riemannZeta) (f := leftPole)
      (analyticAt_logDeriv_riemannZeta hne1 hz).continuousAt hp.continuousAt
  unfold leftPoleTerm
  exact (continuous_const.mul h1).mul h2.neg

theorem norm_primeSumTerm_sq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖primeSumTerm x t‖ ^ 2 = x⁻¹ / 4 * ‖primeSum x t‖ ^ 2 := by
  have hre : ((-(1 / 2) : ℂ) + t * I).re = -(1 / 2) := by simp
  have hsq : (x ^ (-(1 / 2) : ℝ)) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num [Real.rpow_neg_one]
  have hc : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  rw [primeSumTerm, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, hre, hc, mul_pow,
    mul_pow, hsq]
  ring

theorem integral_norm_primeSumTerm_sq_le {x T : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, ‖primeSumTerm x t‖ ^ 2 ≤
      T / 4 * (Real.log x + primeSquareConstant) +
        meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  simp_rw [norm_primeSumTerm_sq hx0]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hT]
  have h1 := integral_norm_primeSum_sq_le hx0 hT
  have h2 := primeSquareMean_le hx
  have h3 := primeMoment_le hx
  have hM := meanValueConstant_nonneg
  set S1 := ∑' n : ℕ, primeWeight x n ^ 2
  set S2 := ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2
  have hxi : 0 ≤ x⁻¹ / 4 := by positivity
  calc x⁻¹ / 4 * ∫ t in (0 : ℝ)..T, ‖primeSum x t‖ ^ 2 ≤
      x⁻¹ / 4 * (T * S1 + meanValueConstant * S2) := mul_le_mul_of_nonneg_left h1 hxi
    _ = T / 4 * (S1 / x) + meanValueConstant / 4 * (S2 / x) := by ring
    _ ≤ T / 4 * (Real.log x + primeSquareConstant) +
        meanValueConstant / 4 * (primeMomentConstant * x * (Real.log x + 1) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h3 (div_nonneg hM (by norm_num)))
    _ = _ := by ring

theorem norm_leftPoleTerm_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖leftPoleTerm x t‖ ≤ x⁻¹ * (Real.log (|t| + 2) + logDerivLeftConstant) / 2 := by
  have hl : leftPole t = ((-(1 / 2) : ℝ) : ℂ) + t * I := by simp [leftPole]
  have hb := norm_logDeriv_riemannZeta_left t
  have hre : ((-1 : ℂ) + t * I).re = -1 := by simp
  have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [leftPoleTerm, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_neg, hl, hre,
    Real.rpow_neg_one, hc]
  calc 1 / 2 * x⁻¹ * ‖logDeriv riemannZeta (((-(1 / 2) : ℝ) : ℂ) + t * I)‖ ≤
      1 / 2 * x⁻¹ * (Real.log (|t| + 2) + logDerivLeftConstant) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem integral_norm_leftPoleTerm_sq_le {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, ‖leftPoleTerm x t‖ ^ 2 ≤
      (√T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant)) ^ 2 := by
  have hC := logDerivLeftConstant_nonneg
  set c := x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) / 2 with hc
  have hpt : ∀ t ∈ Icc (0 : ℝ) T, ‖leftPoleTerm x t‖ ^ 2 ≤ c ^ 2 := by
    intro t ht
    have h1 := norm_leftPoleTerm_le hx t
    have hlog : Real.log (|t| + 2) ≤ Real.log (T + 2) := by
      rw [abs_of_nonneg ht.1]
      exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hxi : 0 ≤ x⁻¹ := by positivity
    have h2 : ‖leftPoleTerm x t‖ ≤ c := by
      refine h1.trans ?_
      rw [hc]
      have := mul_le_mul_of_nonneg_left (add_le_add_right hlog logDerivLeftConstant) hxi
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hs : √T ^ 2 = T := Real.sq_sqrt hT
  rw [← intervalIntegral.integral_of_le hT]
  calc ∫ t in (0 : ℝ)..T, ‖leftPoleTerm x t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, c ^ 2 :=
        intervalIntegral.integral_mono_on hT
          (((continuous_leftPoleTerm hx).norm.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = T * c ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ = _ := by
        rw [hc]
        linear_combination (-(x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) / 2) ^ 2) * hs

def remainderConstant : ℝ := 512 * Real.pi + 2 * explicitRemainderConstant ^ 2 + 1

theorem remainderConstant_pos : 0 < remainderConstant := by
  unfold remainderConstant
  positivity

theorem norm_remainder_sq_le {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ^ 2 ≤
      512 * x * (1 + t ^ 2)⁻¹ + 2 * explicitRemainderConstant ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h : ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ≤
      16 * x ^ (1 / 2 : ℝ) / (1 + t ^ 2) + explicitRemainderConstant * x ^ (-(5 / 4) : ℝ) :=
    explicit_formula hx
  have h1 : x ^ (-(5 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have h0 : 0 ≤ x ^ (-(5 / 4) : ℝ) := by positivity
  have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hk : 0 < 1 + t ^ 2 := by positivity
  set C := explicitRemainderConstant
  set a := 16 * x ^ (1 / 2 : ℝ) / (1 + t ^ 2) with ha
  have h2 : ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ≤ a + |C| := by
    refine h.trans (add_le_add le_rfl ?_)
    calc C * x ^ (-(5 / 4) : ℝ) ≤ |C| * x ^ (-(5 / 4) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = |C| := mul_one _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine h3.trans ?_
  have h4 : a ^ 2 ≤ 256 * x * (1 + t ^ 2)⁻¹ := by
    rw [ha, div_pow, mul_pow, hsq, div_eq_mul_inv]
    have hi : ((1 + t ^ 2) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
      apply inv_anti₀ hk
      nlinarith [mul_nonneg hk.le (sq_nonneg t)]
    have e : (16 : ℝ) ^ 2 = 256 := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have h5 : (a + |C|) ^ 2 ≤ 2 * a ^ 2 + 2 * |C| ^ 2 := by nlinarith [sq_nonneg (a - |C|)]
  rw [sq_abs] at h5
  linarith

theorem integral_norm_remainder_sq_le {x T : ℝ} (hx : 1 ≤ x) (hxT : x ≤ T) :
    ∫ t in Ioc 0 T, ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ^ 2 ≤
      remainderConstant * T := by
  have hx0 : 0 < x := by linarith
  have hT : 0 ≤ T := by linarith
  have hcont : Continuous fun t =>
      ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ^ 2 :=
    ((continuous_zeroSum hx0).sub ((continuous_primeSumTerm hx0).add
      (continuous_leftPoleTerm hx0))).norm.pow 2
  have hk : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀ fun t => by positivity
  have hint : ∫ t in (0 : ℝ)..T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arctan)
      (f' := fun t : ℝ => (1 + t ^ 2)⁻¹) (a := 0) (b := T)
      (fun t _ => by simpa [one_div] using Real.hasDerivAt_arctan t) (hk.intervalIntegrable _ _)
    rw [e, Real.arctan_zero, sub_zero]
    linarith [Real.arctan_lt_pi_div_two T, Real.pi_pos]
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_of_le hT]
  calc ∫ t in (0 : ℝ)..T, ‖zeroSum x t - (primeSumTerm x t + leftPoleTerm x t)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (512 * x * (1 + t ^ 2)⁻¹ + 2 * explicitRemainderConstant ^ 2) :=
        intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
          ((show Continuous fun t : ℝ =>
            512 * x * (1 + t ^ 2)⁻¹ + 2 * explicitRemainderConstant ^ 2 from
              (hk.const_mul (512 * x)).add continuous_const).intervalIntegrable _ _)
          fun t _ => norm_remainder_sq_le hx t
    _ = 512 * x * (∫ t in (0 : ℝ)..T, (1 + t ^ 2)⁻¹) +
        T * (2 * explicitRemainderConstant ^ 2) := by
        rw [intervalIntegral.integral_add ((hk.const_mul _).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ 512 * x * Real.pi + T * (2 * explicitRemainderConstant ^ 2) := by
        have : 0 ≤ 512 * x := by positivity
        have := mul_le_mul_of_nonneg_left hint this
        linarith
    _ ≤ remainderConstant * T := by
        unfold remainderConstant
        nlinarith [sq_nonneg explicitRemainderConstant]

theorem integral_norm_zeroSum_sq_le {x T : ℝ} (hx : 1 ≤ x) (hxT : x ≤ T) :
    ∫ t in Ioc 0 T, ‖zeroSum x t‖ ^ 2 ≤
      (√(T / 4 * (Real.log x + primeSquareConstant + 1) +
          meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2) +
        √T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) +
        √(remainderConstant * T)) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hT : 0 ≤ T := hT0.le
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hM := meanValueConstant_nonneg
  have hC3 := primeSquareConstant_nonneg
  have hC4 := primeMomentConstant_nonneg
  have hC1 := logDerivLeftConstant_nonneg
  set A := primeSumTerm x
  set B := leftPoleTerm x
  set FA := √(T / 4 * (Real.log x + primeSquareConstant + 1) +
    meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2) with hFA
  set FB := √T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) with hFB
  set FR := √(remainderConstant * T) with hFR
  have hinA : 0 ≤ T / 4 * (Real.log x + primeSquareConstant + 1) +
      meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2 := by positivity
  have hFA0 : 0 < FA := Real.sqrt_pos.mpr (by
    have : 0 < T / 4 * (Real.log x + primeSquareConstant + 1) := by positivity
    have : 0 ≤ meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2 := by
      positivity
    linarith)
  have hFB0 : 0 < FB := by
    have h2 : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
    have h3 : 0 < √T := Real.sqrt_pos.mpr hT0
    positivity
  have hFR0 : 0 < FR := Real.sqrt_pos.mpr (mul_pos remainderConstant_pos hT0)
  have hcA := continuous_primeSumTerm hx0
  have hcB := continuous_leftPoleTerm hx0
  have hcZ := continuous_zeroSum hx0
  have hIA : ∫ t in Ioc 0 T, ‖A t‖ ^ 2 ≤ FA ^ 2 := by
    rw [hFA, Real.sq_sqrt hinA]
    have := integral_norm_primeSumTerm_sq_le hx hT
    linarith
  have hIB : ∫ t in Ioc 0 T, ‖B t‖ ^ 2 ≤ FB ^ 2 := integral_norm_leftPoleTerm_sq_le hx0 hT
  have hIR : ∫ t in Ioc 0 T, ‖zeroSum x t - (A t + B t)‖ ^ 2 ≤ FR ^ 2 := by
    rw [hFR, Real.sq_sqrt (mul_pos remainderConstant_pos hT0).le]
    exact integral_norm_remainder_sq_le hx hxT
  have hon : ∀ {f : ℝ → ℂ}, Continuous f →
      Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Ioc 0 T)) := fun hf =>
    ((hf.norm.pow 2).integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have step1 := integral_norm_add_sq_le hcA.aestronglyMeasurable hcB.aestronglyMeasurable
    (hon hcA) (hon hcB) hFA0 hFB0 hIA hIB
  have hcR : Continuous fun t => zeroSum x t - (A t + B t) := hcZ.sub (hcA.add hcB)
  have step2 := integral_norm_add_sq_le (f := fun t => A t + B t)
    (g := fun t => zeroSum x t - (A t + B t)) (hcA.add hcB).aestronglyMeasurable
    hcR.aestronglyMeasurable step1.1 (hon hcR) (add_pos hFA0 hFB0) hFR0 step1.2 hIR
  have e : ∀ t, A t + B t + (zeroSum x t - (A t + B t)) = zeroSum x t := fun t => by ring
  simp only [e] at step2
  exact step2.2

def truncationConstant : ℝ :=
  4 * zeroTailConstant ^ 2 * (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ)) + 1

theorem integrable_one_add_abs_rpow :
    Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
  simpa [Real.norm_eq_abs] using h

theorem truncationConstant_pos : 0 < truncationConstant := by
  unfold truncationConstant
  have h1 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ) := integral_nonneg fun t => by positivity
  have h2 : 0 ≤ 4 * zeroTailConstant ^ 2 := by positivity
  have := mul_nonneg h2 h1
  linarith

theorem truncationBound_sq_le (T t : ℝ) :
    truncationBound T t ^ 2 ≤ 2 * zeroTailConstant ^ 2 * Real.log (T + 6) ^ 2 *
      ((1 + |t|) ^ (-(3 / 2) : ℝ) + (1 + |t - T|) ^ (-(3 / 2) : ℝ)) := by
  have e : ∀ y : ℝ, 0 ≤ y → (y ^ (-(3 / 4) : ℝ)) ^ 2 = y ^ (-(3 / 2) : ℝ) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  unfold truncationBound
  set u := (1 + |t|) ^ (-(3 / 4) : ℝ)
  set v := (1 + |t - T|) ^ (-(3 / 4) : ℝ)
  have hu : u ^ 2 = (1 + |t|) ^ (-(3 / 2) : ℝ) := e _ (by positivity)
  have hv : v ^ 2 = (1 + |t - T|) ^ (-(3 / 2) : ℝ) := e _ (by positivity)
  rw [← hu, ← hv]
  have h : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  have h0 : 0 ≤ zeroTailConstant ^ 2 * Real.log (T + 6) ^ 2 := by positivity
  calc (zeroTailConstant * Real.log (T + 6) * (u + v)) ^ 2 =
      zeroTailConstant ^ 2 * Real.log (T + 6) ^ 2 * (u + v) ^ 2 := by ring
    _ ≤ zeroTailConstant ^ 2 * Real.log (T + 6) ^ 2 * (2 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

theorem integral_norm_truncation_sq_le {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    Integrable (fun t => ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2) ∧
    ∫ t, ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 ≤
      truncationConstant * Real.log (T + 6) ^ 2 := by
  have hi := integrable_one_add_abs_rpow
  have hi' : Integrable fun t : ℝ => (1 + |t - T|) ^ (-(3 / 2) : ℝ) := hi.comp_sub_right T
  set c := 2 * zeroTailConstant ^ 2 * Real.log (T + 6) ^ 2 with hc
  have hM : Integrable fun t : ℝ =>
      c * ((1 + |t|) ^ (-(3 / 2) : ℝ) + (1 + |t - T|) ^ (-(3 / 2) : ℝ)) :=
    (hi.add hi').const_mul c
  have hpt : ∀ t, ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 ≤
      c * ((1 + |t|) ^ (-(3 / 2) : ℝ) + (1 + |t - T|) ^ (-(3 / 2) : ℝ)) := fun t =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_zeroSumTrunc_sub_le hx hT t) 2).trans
      (truncationBound_sq_le T t)
  have hmeas : AEStronglyMeasurable
      (fun t => ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2) volume :=
    (((continuous_zeroSumTrunc T).aestronglyMeasurable.sub
      ((continuous_zeroSum hx).aestronglyMeasurable.indicator measurableSet_Icc)).norm.pow 2)
  have hI : Integrable
      (fun t => ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2) :=
    hM.mono' hmeas (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  refine ⟨hI, ?_⟩
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (1 + |t|) ^ (-(3 / 2) : ℝ)) T
  beta_reduce at hshift
  have h0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ) := integral_nonneg fun t => by positivity
  calc ∫ t, ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 ≤
      ∫ t, c * ((1 + |t|) ^ (-(3 / 2) : ℝ) + (1 + |t - T|) ^ (-(3 / 2) : ℝ)) :=
        integral_mono hI hM hpt
    _ = c * ((∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ)) + ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ)) := by
        rw [integral_const_mul, integral_add hi hi', hshift]
    _ ≤ truncationConstant * Real.log (T + 6) ^ 2 := by
        rw [hc]
        unfold truncationConstant
        have hl : 0 ≤ Real.log (T + 6) ^ 2 := sq_nonneg _
        have hz : 0 ≤ zeroTailConstant ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hz hl) h0]

theorem integral_norm_zeroSumTrunc_sq_le {x T : ℝ} (hx : 1 ≤ x) (hxT : x ≤ T) :
    ∫ t, ‖zeroSumTrunc T x t‖ ^ 2 ≤
      (√(T / 4 * (Real.log x + primeSquareConstant + 1) +
          meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2) +
        √T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) +
        √(remainderConstant * T) + √truncationConstant * Real.log (T + 6)) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set F := √(T / 4 * (Real.log x + primeSquareConstant + 1) +
          meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2) +
        √T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) +
        √(remainderConstant * T) with hF
  have hJ := integral_norm_zeroSum_sq_le hx hxT
  rw [← hF] at hJ
  have hF0 : 0 < F := by
    have h1 : 0 < √(remainderConstant * T) :=
      Real.sqrt_pos.mpr (mul_pos remainderConstant_pos hT0)
    have h2 : 0 ≤ √T / 2 * x⁻¹ * (Real.log (T + 2) + logDerivLeftConstant) := by
      have := logDerivLeftConstant_nonneg
      have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
      positivity
    have h3 := Real.sqrt_nonneg (T / 4 * (Real.log x + primeSquareConstant + 1) +
          meanValueConstant * primeMomentConstant / 4 * x * (Real.log x + 1) ^ 2)
    linarith
  have hl : 0 < Real.log (T + 6) := Real.log_pos (by linarith)
  have hG0 : 0 < √truncationConstant * Real.log (T + 6) :=
    mul_pos (Real.sqrt_pos.mpr truncationConstant_pos) hl
  have hcZ := continuous_zeroSum hx0
  have hind : ∀ t, ‖Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 =
      Set.indicator (Icc 0 T) (fun t => ‖zeroSum x t‖ ^ 2) t := by
    intro t
    by_cases h : t ∈ Icc 0 T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
      norm_num
  have hfun : (fun t => ‖Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2) =
      Set.indicator (Icc 0 T) (fun t => ‖zeroSum x t‖ ^ 2) := funext hind
  have hf2 : Integrable (fun t => ‖Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2) := by
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((hcZ.norm.pow 2).integrableOn_Icc)
  have hfF : ∫ t, ‖Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 ≤ F ^ 2 := by
    rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
    exact hJ
  obtain ⟨hD1, hD2⟩ := integral_norm_truncation_sq_le hx0 hT0
  have hgG : ∫ t, ‖zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t‖ ^ 2 ≤
      (√truncationConstant * Real.log (T + 6)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt truncationConstant_pos.le]
    exact hD2
  have h := integral_norm_add_sq_le (f := Set.indicator (Icc 0 T) (zeroSum x))
    (g := fun t => zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t)
    (hcZ.aestronglyMeasurable.indicator measurableSet_Icc)
    ((continuous_zeroSumTrunc T).aestronglyMeasurable.sub
      (hcZ.aestronglyMeasurable.indicator measurableSet_Icc)) hf2 hD1 hF0 hG0 hfF hgG
  have e : ∀ t, Set.indicator (Icc 0 T) (zeroSum x) t +
      (zeroSumTrunc T x t - Set.indicator (Icc 0 T) (zeroSum x) t) = zeroSumTrunc T x t :=
    fun t => by ring
  simp only [e] at h
  exact h.2

end B0095
