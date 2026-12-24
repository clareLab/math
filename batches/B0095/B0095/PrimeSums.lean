module

public import B0095.MellinKernel
public import SelbergOrthogonality.ShortPrimes.Main
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section

noncomputable section

namespace B0095

open Real Finset Filter MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt Chebyshev

def psiErrorConstant : ℝ := max (Classical.choose Selberg.ShortPrimes.errPsi_le) 0

def psiError (y : ℝ) : ℝ := psiErrorConstant * (√y * Real.log (y + 2) ^ 2 + 1)

theorem psiErrorConstant_nonneg : 0 ≤ psiErrorConstant := le_max_right _ _

theorem psiError_nonneg (y : ℝ) : 0 ≤ psiError y := by
  unfold psiError
  have := psiErrorConstant_nonneg
  positivity

theorem abs_psi_sub_le {y : ℝ} (hy : 0 ≤ y) : |ψ y - y| ≤ psiError y := by
  have h := Classical.choose_spec Selberg.ShortPrimes.errPsi_le y hy
  unfold Selberg.ShortPrimes.errPsi at h
  refine h.trans ?_
  unfold psiError psiErrorConstant
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem psi_le_add {y : ℝ} (hy : 0 ≤ y) : ψ y ≤ y + psiError y := by
  have := (abs_le.mp (abs_psi_sub_le hy)).2
  linarith

theorem sub_le_psi {y : ℝ} (hy : 0 ≤ y) : y - psiError y ≤ ψ y := by
  have := (abs_le.mp (abs_psi_sub_le hy)).1
  linarith

theorem psiError_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : psiError s ≤ psiError t := by
  unfold psiError
  have := psiErrorConstant_nonneg
  have h1 : √s ≤ √t := Real.sqrt_le_sqrt hst
  have h2 : Real.log (s + 2) ≤ Real.log (t + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ Real.log (s + 2) := Real.log_nonneg (by linarith)
  gcongr

theorem log_cube_le {t : ℝ} (ht : 1 ≤ t) : Real.log (t + 2) ^ 3 ≤ 3456 * t ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_rpow_div (x := t + 2) (by linarith) (by norm_num : (0 : ℝ) < 1 / 12)
  have h0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have h2 : Real.log (t + 2) ≤ 12 * (t + 2) ^ (1 / 12 : ℝ) := by linarith
  have h3 : Real.log (t + 2) ^ 3 ≤ (12 * (t + 2) ^ (1 / 12 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ h0 h2 3
  have h4 : (12 * (t + 2) ^ (1 / 12 : ℝ)) ^ 3 = 1728 * (t + 2) ^ (1 / 4 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((t + 2) ^ (1 / 12 : ℝ)), ← Real.rpow_mul (by linarith)]
    norm_num
  have h5 : (t + 2) ^ (1 / 4 : ℝ) ≤ (3 * t) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h6 : (3 * t) ^ (1 / 4 : ℝ) = 3 ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h7 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    have hs : √(3 : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have h8 : 0 ≤ t ^ (1 / 4 : ℝ) := by positivity
  nlinarith

def psiLogConstant : ℝ := 6912 * psiErrorConstant

theorem psiLogConstant_nonneg : 0 ≤ psiLogConstant := by
  unfold psiLogConstant
  have := psiErrorConstant_nonneg
  positivity

theorem log_mul_psiError_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 2) * psiError t ≤ psiLogConstant * t ^ (3 / 4 : ℝ) := by
  have hA := psiErrorConstant_nonneg
  have hc := log_cube_le ht
  have hl1 : 1 ≤ Real.log (t + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hsq : √t * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    norm_num
  have ht14 : t ^ (1 / 4 : ℝ) ≤ t ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hl3 : Real.log (t + 2) ≤ Real.log (t + 2) ^ 3 := by
    simpa using pow_le_pow_right₀ hl1 (show 1 ≤ 3 by norm_num)
  have hsqt : 0 ≤ √t := Real.sqrt_nonneg t
  unfold psiError psiLogConstant
  have e : Real.log (t + 2) * (psiErrorConstant * (√t * Real.log (t + 2) ^ 2 + 1)) =
      psiErrorConstant * (√t * Real.log (t + 2) ^ 3 + Real.log (t + 2)) := by ring
  rw [e]
  have h1 : √t * Real.log (t + 2) ^ 3 ≤ 3456 * t ^ (3 / 4 : ℝ) := by
    calc √t * Real.log (t + 2) ^ 3 ≤ √t * (3456 * t ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc hsqt
      _ = 3456 * t ^ (3 / 4 : ℝ) := by rw [← hsq]; ring
  have h2 : Real.log (t + 2) ≤ 3456 * t ^ (3 / 4 : ℝ) := by linarith
  nlinarith

theorem integral_psi_ge {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - x * psiError x ≤ ∫ t in Ioc 0 x, ψ t := by
  have hint : IntegrableOn (fun t => ψ t) (Ioc 0 x) :=
    (Chebyshev.psi_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self
  have hlow : ∫ t in Ioc 0 x, (t - psiError x) ≤ ∫ t in Ioc 0 x, ψ t := by
    refine setIntegral_mono_on (by
      apply Continuous.integrableOn_Ioc; fun_prop) hint measurableSet_Ioc fun t ht => ?_
    have h1 := sub_le_psi ht.1.le
    have h2 := psiError_mono ht.1.le ht.2
    linarith
  refine le_trans (le_of_eq ?_) hlow
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_id,
    intervalIntegral.integral_const]
  simp

theorem sum_mul_vonMangoldt_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ) * Λ n ≤ x ^ 2 / 2 + 2 * x * psiError x := by
  have h := sum_mul_eq_sub_integral_mul (fun n => (Λ n : ℝ)) (f := fun t : ℝ => t) hx
    (fun t _ => differentiableAt_id) (by
      simp only [deriv_id'']
      exact integrableOn_const (by simp) (by simp))
  simp only [deriv_id'', one_mul] at h
  have hψ : ∑ k ∈ Icc 0 ⌊x⌋₊, (Λ k : ℝ) = ψ x := (Chebyshev.psi_eq_sum_Icc x).symm
  have hψt : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) = ψ t := fun t =>
    (Chebyshev.psi_eq_sum_Icc t).symm
  simp only [hψt] at h
  rw [h]
  have h1 := psi_le_add hx
  have h2 := integral_psi_ge hx
  nlinarith

def logMulRpowNeg (p t : ℝ) : ℝ := Real.log t * t ^ (-p)

theorem hasDerivAt_logMulRpowNeg {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (logMulRpowNeg p) (t ^ (-p - 1) * (1 - p * Real.log t)) t := by
  have h1 := (Real.hasDerivAt_log ht.ne').fun_mul
    (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht.ne'))
  rw [show logMulRpowNeg p = fun t => Real.log t * t ^ (-p) from rfl]
  convert h1 using 1
  have e : t ^ (-p) = t * t ^ (-p - 1) := by
    rw [show -p = 1 + (-p - 1) by ring, Real.rpow_add ht, Real.rpow_one]
    ring_nf
  have ht' : t ≠ 0 := ht.ne'
  rw [e]
  field_simp
  ring

theorem tail_sum_le {p y N : ℝ} (hp : 2 ≤ p) (hy : 2 ≤ y) (hyN : y ≤ N) :
    ∑ n ∈ Ioc ⌊y⌋₊ ⌊N⌋₊, logMulRpowNeg p n * Λ n ≤
      y ^ (1 - p) * (Real.log y / (p - 1) + 1 / (p - 1) ^ 2) +
        (2 * psiLogConstant + p * psiLogConstant / (p - 3 / 4)) * y ^ (3 / 4 - p) := by
  set g := logMulRpowNeg p with hg
  have hy0 : 0 < y := by linarith
  have hN0 : 0 < N := by linarith
  have hpos : ∀ t ∈ Icc y N, 0 < t := fun t ht => by linarith [ht.1]
  have hderiv : ∀ t ∈ Icc y N, deriv g t = t ^ (-p - 1) * (1 - p * Real.log t) :=
    fun t ht => (hasDerivAt_logMulRpowNeg (hpos t ht)).deriv
  have hcont' : ContinuousOn (fun t : ℝ => t ^ (-p - 1) * (1 - p * Real.log t)) (Icc y N) := by
    refine ContinuousOn.mul ?_ ?_
    · exact fun t ht =>
        (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t ht).ne')).continuousWithinAt
    · exact fun t ht => (continuousAt_const.sub (continuousAt_const.mul
        (Real.continuousAt_log (hpos t ht).ne'))).continuousWithinAt
  have hint : IntegrableOn (deriv g) (Icc y N) :=
    (hcont'.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (fun n => (Λ n : ℝ)) (f := g) hy0.le hyN
    (fun t ht => (hasDerivAt_logMulRpowNeg (hpos t ht)).differentiableAt) hint
  have hψt : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) = ψ t := fun t =>
    (Chebyshev.psi_eq_sum_Icc t).symm
  simp only [hψt] at habel
  rw [habel]
  have hneg : ∀ t ∈ Ioc y N, 0 ≤ -(t ^ (-p - 1) * (1 - p * Real.log t)) := by
    intro t ht
    have hl : 1 ≤ p * Real.log t := by
      have h2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith [ht.1])
      have h3 := Real.log_two_gt_d9
      nlinarith
    have : 0 ≤ t ^ (-p - 1) := by have := hpos t ⟨ht.1.le, ht.2⟩; positivity
    nlinarith
  set g' : ℝ → ℝ := fun t => t ^ (-p - 1) * (1 - p * Real.log t) with hg'
  have hEcont : ContinuousOn psiError (Icc y N) := by
    unfold psiError
    refine continuousOn_const.mul (ContinuousOn.add (ContinuousOn.mul
      Real.continuous_sqrt.continuousOn (ContinuousOn.pow (Real.continuousOn_log.comp
        (continuousOn_id.add continuousOn_const) fun t ht => ?_) 2)) continuousOn_const)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Pi.add_apply, id_eq]
    linarith [ht.1]
  have hψint : IntegrableOn (fun t => ψ t) (Icc y N) :=
    (Chebyshev.psi_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hf1 : IntegrableOn (fun t => g' t * ψ t) (Icc y N) :=
    IntegrableOn.continuousOn_mul hcont' hψint isCompact_Icc
  have hf2 : IntegrableOn (fun t => g' t * (t + psiError t)) (Icc y N) :=
    (hcont'.mul (continuousOn_id.add hEcont)).integrableOn_Icc
  have hcongr : ∫ t in Ioc y N, deriv g t * ψ t = ∫ t in Ioc y N, g' t * ψ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hderiv t ⟨ht.1.le, ht.2⟩, hg']
  have hmono : ∫ t in Ioc y N, g' t * (t + psiError t) ≤ ∫ t in Ioc y N, g' t * ψ t :=
    setIntegral_mono_on (hf2.mono_set Ioc_subset_Icc_self) (hf1.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ht => by
        have h1 := hneg t ht
        have h2 := psi_le_add (show 0 ≤ t by linarith [ht.1])
        simp only [hg'] at h1 ⊢
        nlinarith
  rw [hcongr]
  set G : ℝ → ℝ := fun t => -(t ^ (1 - p) * (Real.log t / (p - 1) + 1 / (p - 1) ^ 2)) with hG
  have hp1 : p - 1 ≠ 0 := by linarith
  have hGd : ∀ t ∈ uIcc y N, HasDerivAt G (g t) t := by
    intro t ht
    rw [uIcc_of_le hyN] at ht
    have ht0 := hpos t ht
    have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - p) (Or.inl ht0.ne')).mul
      (((Real.hasDerivAt_log ht0.ne').div_const (p - 1)).add_const (1 / (p - 1) ^ 2))
    convert h1.neg using 1
    have e1 : t ^ (1 - p - 1) = t ^ (-p) := by ring_nf
    have e2 : t ^ (1 - p) = t * t ^ (-p) := by
      rw [show (1 - p) = 1 + (-p) by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [hg, logMulRpowNeg, e1, e2]
    field_simp
    ring
  have hHd : ∀ t ∈ uIcc y N, HasDerivAt (fun t => t * g t) (g' t * t + g t) t := by
    intro t ht
    rw [uIcc_of_le hyN] at ht
    have h1 : HasDerivAt (fun t => t * g t)
        (1 * g t + t * (t ^ (-p - 1) * (1 - p * Real.log t))) t :=
      (hasDerivAt_id' t).fun_mul (hasDerivAt_logMulRpowNeg (p := p) (hpos t ht))
    convert h1 using 1
    simp only [hg']
    ring
  have hgcont : ContinuousOn g (Icc y N) := fun t ht =>
    (hasDerivAt_logMulRpowNeg (p := p) (hpos t ht)).continuousAt.continuousWithinAt
  have hIg : ∫ t in y..N, g t = G N - G y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
      ((hgcont.mono (by rw [uIcc_of_le hyN])).intervalIntegrable)
  have hIH : ∫ t in y..N, (g' t * t + g t) = N * g N - y * g y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hHd
      (((hcont'.mul continuousOn_id).add hgcont).mono (by rw [uIcc_of_le hyN])).intervalIntegrable
  have hIt : ∫ t in y..N, g' t * t = (N * g N - y * g y) - (G N - G y) := by
    rw [← hIH, ← hIg, ← intervalIntegral.integral_sub (f := fun t => g' t * t + g t) (g := g)
      (((hcont'.mul continuousOn_id).add hgcont).mono (by rw [uIcc_of_le hyN])).intervalIntegrable
      ((hgcont.mono (by rw [uIcc_of_le hyN])).intervalIntegrable)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hr : -p - 1 / 4 ≠ -1 := by intro h; linarith
  have h0 : (0 : ℝ) ∉ uIcc y N := by rw [uIcc_of_le hyN]; intro h; linarith [h.1]
  have hIr : ∫ t in y..N, t ^ (-p - 1 / 4) = (N ^ (3 / 4 - p) - y ^ (3 / 4 - p)) / (3 / 4 - p) := by
    rw [integral_rpow (Or.inr ⟨hr, h0⟩)]
    congr 1 <;> ring_nf
  have hKE : ∀ t ∈ Icc y N, -g' t * psiError t ≤ p * psiLogConstant * t ^ (-p - 1 / 4) := by
    intro t ht
    have ht0 := hpos t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have hl := log_mul_psiError_le ht1
    have hlt : Real.log t ≤ Real.log (t + 2) := Real.log_le_log ht0 (by linarith)
    have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hE0 := psiError_nonneg t
    have hpow : t ^ (-p - 1) * t ^ (3 / 4 : ℝ) = t ^ (-p - 1 / 4) := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have hp0 : 0 ≤ t ^ (-p - 1) := by positivity
    have e : -g' t * psiError t = t ^ (-p - 1) * ((p * Real.log t - 1) * psiError t) := by
      simp only [hg']
      ring
    rw [e, ← hpow]
    have h3 : (p * Real.log t - 1) * psiError t ≤ p * (Real.log (t + 2) * psiError t) := by
      nlinarith [mul_le_mul_of_nonneg_left hlt (mul_nonneg (by linarith : (0 : ℝ) ≤ p) hE0)]
    calc t ^ (-p - 1) * ((p * Real.log t - 1) * psiError t)
        ≤ t ^ (-p - 1) * (p * (psiLogConstant * t ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hl (by linarith)))
            hp0
      _ = p * psiLogConstant * (t ^ (-p - 1) * t ^ (3 / 4 : ℝ)) := by ring
  have hIE : ∫ t in y..N, -g' t * psiError t ≤
      p * psiLogConstant * y ^ (3 / 4 - p) / (p - 3 / 4) := by
    calc ∫ t in y..N, -g' t * psiError t ≤ ∫ t in y..N, p * psiLogConstant * t ^ (-p - 1 / 4) :=
          intervalIntegral.integral_mono_on hyN
            ((hcont'.neg.mul hEcont).mono (by rw [uIcc_of_le hyN])).intervalIntegrable
            (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hyN]
                exact continuousOn_const.mul fun t ht =>
                  (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t ht).ne')).continuousWithinAt)
            hKE
      _ = p * psiLogConstant * ((N ^ (3 / 4 - p) - y ^ (3 / 4 - p)) / (3 / 4 - p)) := by
          rw [intervalIntegral.integral_const_mul, hIr]
      _ ≤ p * psiLogConstant * y ^ (3 / 4 - p) / (p - 3 / 4) := by
          have hN0' : 0 ≤ N ^ (3 / 4 - p) := by positivity
          have hc := psiLogConstant_nonneg
          rw [show (N ^ (3 / 4 - p) - y ^ (3 / 4 - p)) / (3 / 4 - p) =
            (y ^ (3 / 4 - p) - N ^ (3 / 4 - p)) / (p - 3 / 4) by
              rw [← neg_div_neg_eq]; ring_nf]
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hsplit : ∫ t in Ioc y N, g' t * (t + psiError t) =
      (∫ t in y..N, g' t * t) - ∫ t in y..N, -g' t * psiError t := by
    rw [← intervalIntegral.integral_of_le hyN, ← intervalIntegral.integral_sub
      (f := fun t => g' t * t) (g := fun t => -g' t * psiError t)
      ((hcont'.mul continuousOn_id).mono (by rw [uIcc_of_le hyN])).intervalIntegrable
      ((hcont'.neg.mul hEcont).mono (by rw [uIcc_of_le hyN])).intervalIntegrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hψN := psi_le_add hN0.le
  have hψy := sub_le_psi hy0.le
  have hgN0 : 0 ≤ g N := by
    simp only [hg, logMulRpowNeg]
    exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hgy0 : 0 ≤ g y := by
    simp only [hg, logMulRpowNeg]
    exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hGN : G N ≤ 0 := by
    simp only [hG]
    have : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have : 0 < p - 1 := by linarith
    have : 0 ≤ N ^ (1 - p) := by positivity
    have : 0 ≤ Real.log N / (p - 1) + 1 / (p - 1) ^ 2 := by positivity
    nlinarith
  have hEb : ∀ z : ℝ, y ≤ z → g z * psiError z ≤ psiLogConstant * y ^ (3 / 4 - p) := by
    intro z hz
    have hz0 : 0 < z := by linarith
    have hz1 : 1 ≤ z := by linarith
    have hl := log_mul_psiError_le hz1
    have hlz : Real.log z ≤ Real.log (z + 2) := Real.log_le_log hz0 (by linarith)
    have hE0 := psiError_nonneg z
    have hzp : 0 ≤ z ^ (-p) := by positivity
    have hpow : z ^ (-p) * z ^ (3 / 4 : ℝ) = z ^ (3 / 4 - p) := by
      rw [← Real.rpow_add hz0]
      ring_nf
    have hmono : z ^ (3 / 4 - p) ≤ y ^ (3 / 4 - p) :=
      Real.rpow_le_rpow_of_nonpos hy0 hz (by linarith)
    simp only [hg, logMulRpowNeg]
    calc Real.log z * z ^ (-p) * psiError z ≤ z ^ (-p) * (Real.log (z + 2) * psiError z) := by
          nlinarith [mul_le_mul_of_nonneg_left hlz (mul_nonneg hzp hE0)]
      _ ≤ z ^ (-p) * (psiLogConstant * z ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hl hzp
      _ = psiLogConstant * z ^ (3 / 4 - p) := by rw [← hpow]; ring
      _ ≤ psiLogConstant * y ^ (3 / 4 - p) :=
          mul_le_mul_of_nonneg_left hmono psiLogConstant_nonneg
  have hEN := hEb N hyN
  have hEy := hEb y le_rfl
  have hGy : -G y = y ^ (1 - p) * (Real.log y / (p - 1) + 1 / (p - 1) ^ 2) := by
    simp only [hG]
    ring
  have hfin : g N * ψ N - g y * ψ y - ∫ t in Ioc y N, g' t * ψ t ≤
      g N * psiError N + g y * psiError y + (G N - G y) +
        p * psiLogConstant * y ^ (3 / 4 - p) / (p - 3 / 4) := by
    have hA : g N * ψ N ≤ g N * (N + psiError N) := mul_le_mul_of_nonneg_left hψN hgN0
    have hB : -(g y * ψ y) ≤ -(g y * (y - psiError y)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hψy hgy0)
    rw [hsplit, hIt] at hmono
    linarith
  refine hfin.trans ?_
  rw [show g N * psiError N + g y * psiError y + (G N - G y) +
      p * psiLogConstant * y ^ (3 / 4 - p) / (p - 3 / 4) =
      -G y + G N + (g N * psiError N + g y * psiError y) +
        p * psiLogConstant / (p - 3 / 4) * y ^ (3 / 4 - p) by ring, hGy]
  nlinarith

def primeWeight (x : ℝ) (n : ℕ) : ℝ := Λ n * mellinWeight (x / n)

theorem primeWeight_nonneg (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 ≤ primeWeight x n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeWeight]
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mellinWeight_pos (div_pos hx (Nat.cast_pos.mpr hn))).le

theorem mellinWeight_sq_le_inv {y : ℝ} (hy : 0 < y) : mellinWeight y ^ 2 ≤ y⁻¹ := by
  have h1 : mellinWeight y ≤ y ^ (-(1 / 2) : ℝ) := min_le_left _ _
  have h0 := (mellinWeight_pos hy).le
  calc mellinWeight y ^ 2 ≤ (y ^ (-(1 / 2) : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = y⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
        norm_num [Real.rpow_neg_one]

theorem mellinWeight_sq_le_cube {y : ℝ} (hy : 0 < y) : mellinWeight y ^ 2 ≤ y ^ 3 := by
  have h1 : mellinWeight y ≤ y ^ (3 / 2 : ℝ) := min_le_right _ _
  have h0 := (mellinWeight_pos hy).le
  calc mellinWeight y ^ 2 ≤ (y ^ (3 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = y ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
        norm_num

theorem vonMangoldt_sq_le_log (n : ℕ) : Λ n ^ 2 ≤ Λ n * Real.log n := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log
    ArithmeticFunction.vonMangoldt_nonneg

theorem vonMangoldt_sq_le (n : ℕ) : Λ n ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_rpow_div (x := n) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h1 : Λ n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := ArithmeticFunction.vonMangoldt_le_log (n := n)
    linarith
  have h2 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  calc Λ n ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
    _ = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_pow, h2]; norm_num

theorem summable_vonMangoldt_sq_div {q : ℝ} (hq : 3 / 2 < q) :
    Summable fun n : ℕ => Λ n ^ 2 / (n : ℝ) ^ q := by
  have hs : Summable fun n : ℕ => 16 * (n : ℝ) ^ (1 / 2 - q) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 16
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hn0]
  simpa using vonMangoldt_sq_le n

theorem primeWeight_sq_le_cube {x : ℝ} (hx : 0 < x) (n : ℕ) :
    primeWeight x n ^ 2 ≤ x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeWeight]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := mellinWeight_sq_le_cube (div_pos hx hn0)
  rw [primeWeight, mul_pow]
  simp only [Real.rpow_ofNat]
  calc Λ n ^ 2 * mellinWeight (x / n) ^ 2 ≤ Λ n ^ 2 * (x / n) ^ 3 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ 3) := by rw [div_pow]; ring

theorem primeWeight_sq_le_inv {x : ℝ} (hx : 0 < x) (n : ℕ) :
    primeWeight x n ^ 2 ≤ Λ n ^ 2 * (n / x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeWeight]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := mellinWeight_sq_le_inv (div_pos hx hn0)
  rw [primeWeight, mul_pow, inv_div] at *
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem summable_primeWeight_sq {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => primeWeight x n ^ 2 :=
  ((summable_vonMangoldt_sq_div (by norm_num : (3 / 2 : ℝ) < 3)).mul_left (x ^ 3)).of_nonneg_of_le
    (fun n => sq_nonneg _) (primeWeight_sq_le_cube hx)

theorem summable_mul_primeWeight_sq {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => (n : ℝ) * primeWeight x n ^ 2 := by
  refine ((summable_vonMangoldt_sq_div (by norm_num : (3 / 2 : ℝ) < 2)).mul_left
    (x ^ 3)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := primeWeight_sq_le_cube hx n
  have e : (n : ℝ) * (x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ))) =
      x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ)) := by
    have hn' : (n : ℝ) ≠ 0 := hn0.ne'
    simp only [Real.rpow_ofNat]
    field_simp
  calc (n : ℝ) * primeWeight x n ^ 2 ≤ (n : ℝ) * (x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h hn0.le
    _ = _ := e

theorem range_succ_eq_Icc (M : ℕ) : range (M + 1) = Finset.Icc 0 M := by
  ext n
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

theorem tail_partial_le {x p : ℝ} (hp : 2 ≤ p) (hx : 2 ≤ x) (N' : ℕ) :
    ∑ n ∈ range N', logMulRpowNeg p (n + (⌊x⌋₊ + 1) : ℕ) * Λ (n + (⌊x⌋₊ + 1)) ≤
      x ^ (1 - p) * (Real.log x / (p - 1) + 1 / (p - 1) ^ 2) +
        (2 * psiLogConstant + p * psiLogConstant / (p - 3 / 4)) * x ^ (3 / 4 - p) := by
  set M := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hbound0 : 0 ≤ x ^ (1 - p) * (Real.log x / (p - 1) + 1 / (p - 1) ^ 2) +
      (2 * psiLogConstant + p * psiLogConstant / (p - 3 / 4)) * x ^ (3 / 4 - p) := by
    have := psiLogConstant_nonneg
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have : 0 < p - 1 := by linarith
    have : 0 < p - 3 / 4 := by linarith
    positivity
  rcases N' with _ | N'
  · simpa using hbound0
  have hM : (M : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x ≤ ((M + (N' + 1) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one x
    push_cast
    linarith
  have h := tail_sum_le hp hx hxN
  rw [Nat.floor_natCast] at h
  refine le_trans (le_of_eq ?_) h
  have hI : Finset.Ioc M (M + (N' + 1)) = (range (N' + 1)).map (addRightEmbedding (M + 1)) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k - (M + 1), by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  rfl

theorem tsum_tail_le {x p : ℝ} (hp : 2 ≤ p) (hx : 2 ≤ x) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f (n + (⌊x⌋₊ + 1)) ≤ logMulRpowNeg p (n + (⌊x⌋₊ + 1) : ℕ) *
      Λ (n + (⌊x⌋₊ + 1))) :
    ∑' n, f (n + (⌊x⌋₊ + 1)) ≤
      x ^ (1 - p) * (Real.log x / (p - 1) + 1 / (p - 1) ^ 2) +
        (2 * psiLogConstant + p * psiLogConstant / (p - 3 / 4)) * x ^ (3 / 4 - p) :=
  Real.tsum_le_of_sum_range_le (fun _ => hf0 _) fun N' =>
    (Finset.sum_le_sum fun n _ => hf n).trans (tail_partial_le hp hx N')

theorem logMulRpowNeg_mul_ge {x : ℝ} (p : ℝ) {k : ℕ}
    (hk : x < k) (hx : 0 < x) :
    Λ k ^ 2 / (k : ℝ) ^ p ≤ logMulRpowNeg p k * Λ k := by
  have hk0 : (0 : ℝ) < k := hx.trans hk
  rw [logMulRpowNeg, Real.rpow_neg hk0.le, div_eq_mul_inv]
  have := vonMangoldt_sq_le_log k
  have hp0 : 0 ≤ ((k : ℝ) ^ p)⁻¹ := by positivity
  nlinarith

def primeSquareConstant : ℝ :=
  max (2 * psiLogConstant + 1 / 4 + (2 * psiLogConstant + 3 * psiLogConstant / (3 - 3 / 4)))
    (8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ))

theorem primeSquareMean_le {x : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, primeWeight x n ^ 2) / x ≤ Real.log x + primeSquareConstant := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs := summable_primeWeight_sq hx0
  have hD0 : 0 ≤ ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) := tsum_nonneg fun n => by positivity
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h1 : ∑' n : ℕ, primeWeight x n ^ 2 ≤ 8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) := by
      calc ∑' n : ℕ, primeWeight x n ^ 2 ≤ ∑' n : ℕ, x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ)) :=
            hs.tsum_le_tsum (primeWeight_sq_le_cube hx0)
              ((summable_vonMangoldt_sq_div (by norm_num)).mul_left _)
        _ = x ^ 3 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) := tsum_mul_left
        _ ≤ 8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hD0
            exact (pow_le_pow_left₀ hx0.le hx2.le 3).trans (by norm_num)
    have h2 : (∑' n : ℕ, primeWeight x n ^ 2) / x ≤ ∑' n : ℕ, primeWeight x n ^ 2 :=
      div_le_self (tsum_nonneg fun n => sq_nonneg _) hx
    have h3 : 8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ) ≤ primeSquareConstant := le_max_right _ _
    linarith
  set M := ⌊x⌋₊ with hMdef
  have hMx : (M : ℝ) ≤ x := Nat.floor_le hx0.le
  rw [← hs.sum_add_tsum_nat_add (M + 1), range_succ_eq_Icc]
  have hlow : ∑ n ∈ Icc 0 M, primeWeight x n ^ 2 ≤
      Real.log x / x * (x ^ 2 / 2 + 2 * x * psiError x) := by
    calc ∑ n ∈ Icc 0 M, primeWeight x n ^ 2 ≤ ∑ n ∈ Icc 0 M, Real.log x / x * ((n : ℝ) * Λ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hMx
          have h1 := primeWeight_sq_le_inv hx0 n
          have h2 := vonMangoldt_sq_le_log n
          have hln : Real.log n ≤ Real.log x := by
            rcases Nat.eq_zero_or_pos n with rfl | hn0
            · simp [hlog0]
            · exact Real.log_le_log (Nat.cast_pos.mpr hn0) hnx
          have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
          have hnx' : 0 ≤ (n : ℝ) / x := by positivity
          calc primeWeight x n ^ 2 ≤ Λ n ^ 2 * (n / x) := h1
            _ ≤ Λ n * Real.log x * (n / x) := by
                apply mul_le_mul_of_nonneg_right _ hnx'
                nlinarith
            _ = Real.log x / x * ((n : ℝ) * Λ n) := by ring
      _ = Real.log x / x * ∑ n ∈ Icc 0 M, (n : ℝ) * Λ n := by rw [Finset.mul_sum]
      _ ≤ Real.log x / x * (x ^ 2 / 2 + 2 * x * psiError x) :=
          mul_le_mul_of_nonneg_left (sum_mul_vonMangoldt_le hx0.le) (by positivity)
  have hup : ∑' n, primeWeight x (n + (M + 1)) ^ 2 ≤ x ^ 3 *
      (x ^ (1 - 3 : ℝ) * (Real.log x / (3 - 1) + 1 / (3 - 1) ^ 2) +
        (2 * psiLogConstant + 3 * psiLogConstant / (3 - 3 / 4)) * x ^ (3 / 4 - 3 : ℝ)) := by
    rw [← div_le_iff₀' (by positivity)]
    have hdiv : ∑' n, primeWeight x (n + (M + 1)) ^ 2 / x ^ 3 =
        (∑' n, primeWeight x (n + (M + 1)) ^ 2) / x ^ 3 := tsum_div_const
    rw [← hdiv]
    refine tsum_tail_le (p := 3) (f := fun k => primeWeight x k ^ 2 / x ^ 3) (by norm_num) hx2
      (fun n => by positivity) fun n => ?_
    have hk : x < ((n + (M + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one x
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_iff₀ (by positivity)]
    have h1 := primeWeight_sq_le_cube hx0 (n + (M + 1))
    have h2 := logMulRpowNeg_mul_ge 3 hk hx0
    nlinarith [pow_pos hx0 3]
  have hK := log_mul_psiError_le hx
  have hlx : Real.log x ≤ Real.log (x + 2) := Real.log_le_log hx0 (by linarith)
  have hx34 : x ^ (3 / 4 : ℝ) ≤ x := by
    calc x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hE0 := psiError_nonneg x
  have hc0 := psiLogConstant_nonneg
  have hpow1 : x ^ 3 * x ^ (1 - 3 : ℝ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    norm_num
  have hpow2 : x ^ 3 * x ^ (3 / 4 - 3 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    norm_num
  have hcst : 2 * psiLogConstant + 1 / 4 + (2 * psiLogConstant + 3 * psiLogConstant / (3 - 3 / 4)) ≤
      primeSquareConstant := le_max_left _ _
  rw [div_le_iff₀ hx0]
  have hup' : ∑' n, primeWeight x (n + (M + 1)) ^ 2 ≤
      x * (Real.log x / 2 + 1 / 4) +
        (2 * psiLogConstant + 3 * psiLogConstant / (3 - 3 / 4)) * x ^ (3 / 4 : ℝ) := by
    refine hup.trans (le_of_eq ?_)
    rw [mul_add, ← mul_assoc, hpow1, mul_left_comm (x ^ 3), hpow2]
    norm_num
  have hlow' : Real.log x / x * (x ^ 2 / 2 + 2 * x * psiError x) =
      x * Real.log x / 2 + 2 * (Real.log x * psiError x) := by
    field_simp
  have hKx : Real.log x * psiError x ≤ psiLogConstant * x := by
    have : Real.log x * psiError x ≤ Real.log (x + 2) * psiError x :=
      mul_le_mul_of_nonneg_right hlx hE0
    nlinarith
  have hc3 : 0 ≤ 2 * psiLogConstant + 3 * psiLogConstant / (3 - 3 / 4) := by positivity
  nlinarith

def primeMomentConstant : ℝ :=
  max (2 + 2 * psiLogConstant + (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)))
    (8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ))

theorem primeMoment_le {x : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2) / x ≤
      primeMomentConstant * x * (Real.log x + 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs := summable_mul_primeWeight_sq hx0
  have hD0 : 0 ≤ ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) := tsum_nonneg fun n => by positivity
  have hsq1 : 1 ≤ (Real.log x + 1) ^ 2 := by nlinarith
  have hx1 : 1 ≤ x * (Real.log x + 1) ^ 2 := by nlinarith
  have hcube : ∀ n : ℕ, (n : ℝ) * primeWeight x n ^ 2 ≤ x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := primeWeight_sq_le_cube hx0 n
    have e : (n : ℝ) * (x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ))) =
        x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ)) := by
      have hn' : (n : ℝ) ≠ 0 := hn0.ne'
      simp only [Real.rpow_ofNat]
      field_simp
    calc (n : ℝ) * primeWeight x n ^ 2 ≤ (n : ℝ) * (x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h hn0.le
      _ = _ := e
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h1 : ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 ≤
        8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) := by
      calc ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2
          ≤ ∑' n : ℕ, x ^ 3 * (Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ)) :=
            hs.tsum_le_tsum hcube ((summable_vonMangoldt_sq_div (by norm_num)).mul_left _)
        _ = x ^ 3 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) := tsum_mul_left
        _ ≤ 8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hD0
            exact (pow_le_pow_left₀ hx0.le hx2.le 3).trans (by norm_num)
    have h2 : (∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2) / x ≤
        ∑' n : ℕ, (n : ℝ) * primeWeight x n ^ 2 :=
      div_le_self (tsum_nonneg fun n => by positivity) hx
    have h3 : 8 * ∑' n : ℕ, Λ n ^ 2 / (n : ℝ) ^ (2 : ℝ) ≤ primeMomentConstant := le_max_right _ _
    have h4 : 0 ≤ primeMomentConstant := le_trans (by positivity) h3
    nlinarith
  set M := ⌊x⌋₊ with hMdef
  have hMx : (M : ℝ) ≤ x := Nat.floor_le hx0.le
  rw [← hs.sum_add_tsum_nat_add (M + 1), range_succ_eq_Icc]
  have hlow : ∑ n ∈ Icc 0 M, (n : ℝ) * primeWeight x n ^ 2 ≤
      Real.log x * (x ^ 2 / 2 + 2 * x * psiError x) := by
    calc ∑ n ∈ Icc 0 M, (n : ℝ) * primeWeight x n ^ 2 ≤
          ∑ n ∈ Icc 0 M, Real.log x * ((n : ℝ) * Λ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hMx
          have h1 := primeWeight_sq_le_inv hx0 n
          have h2 := vonMangoldt_sq_le_log n
          have hln : Real.log n ≤ Real.log x := by
            rcases Nat.eq_zero_or_pos n with rfl | hn0
            · simp [hlog0]
            · exact Real.log_le_log (Nat.cast_pos.mpr hn0) hnx
          have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hnx' : (n : ℝ) / x ≤ 1 := by rw [div_le_one hx0]; exact hnx
          have hnx0 : 0 ≤ (n : ℝ) / x := by positivity
          calc (n : ℝ) * primeWeight x n ^ 2 ≤ (n : ℝ) * (Λ n ^ 2 * (n / x)) :=
                mul_le_mul_of_nonneg_left h1 hn0
            _ ≤ (n : ℝ) * (Λ n * Real.log x * 1) := by
                apply mul_le_mul_of_nonneg_left _ hn0
                apply mul_le_mul _ hnx' hnx0 (by positivity)
                nlinarith
            _ = Real.log x * ((n : ℝ) * Λ n) := by ring
      _ = Real.log x * ∑ n ∈ Icc 0 M, (n : ℝ) * Λ n := by rw [Finset.mul_sum]
      _ ≤ Real.log x * (x ^ 2 / 2 + 2 * x * psiError x) :=
          mul_le_mul_of_nonneg_left (sum_mul_vonMangoldt_le hx0.le) hlog0
  have hup : ∑' n, ((n + (M + 1) : ℕ) : ℝ) * primeWeight x (n + (M + 1)) ^ 2 ≤ x ^ 3 *
      (x ^ (1 - 2 : ℝ) * (Real.log x / (2 - 1) + 1 / (2 - 1) ^ 2) +
        (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)) * x ^ (3 / 4 - 2 : ℝ)) := by
    rw [← div_le_iff₀' (by positivity)]
    have hdiv : ∑' n, ((n + (M + 1) : ℕ) : ℝ) * primeWeight x (n + (M + 1)) ^ 2 / x ^ 3 =
        (∑' n, ((n + (M + 1) : ℕ) : ℝ) * primeWeight x (n + (M + 1)) ^ 2) / x ^ 3 :=
      tsum_div_const
    rw [← hdiv]
    refine tsum_tail_le (f := fun k => (k : ℝ) * primeWeight x k ^ 2 / x ^ 3) (by norm_num) hx2
      (fun n => by positivity) fun n => ?_
    have hk : x < ((n + (M + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one x
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_iff₀ (by positivity)]
    have h1 := hcube (n + (M + 1))
    have h2 := logMulRpowNeg_mul_ge 2 hk hx0
    nlinarith [pow_pos hx0 3]
  have hK := log_mul_psiError_le hx
  have hlx : Real.log x ≤ Real.log (x + 2) := Real.log_le_log hx0 (by linarith)
  have hx34 : x ^ (3 / 4 : ℝ) ≤ x := by
    calc x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hE0 := psiError_nonneg x
  have hc0 := psiLogConstant_nonneg
  have hpow1 : x ^ 3 * x ^ (1 - 2 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_natCast]
    norm_num
  have hpow2 : x ^ 3 * x ^ (3 / 4 - 2 : ℝ) = x * x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_one_add' hx0.le (by norm_num)]
    norm_num
  have hcst : 2 + 2 * psiLogConstant + (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)) ≤
      primeMomentConstant := le_max_left _ _
  have hup' : ∑' n, ((n + (M + 1) : ℕ) : ℝ) * primeWeight x (n + (M + 1)) ^ 2 ≤
      x ^ 2 * (Real.log x + 1) +
        (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)) * (x * x ^ (3 / 4 : ℝ)) := by
    refine hup.trans (le_of_eq ?_)
    rw [mul_add, ← mul_assoc, hpow1, mul_left_comm (x ^ 3), hpow2]
    norm_num
  have hKx : Real.log x * psiError x ≤ psiLogConstant * x := by
    have : Real.log x * psiError x ≤ Real.log (x + 2) * psiError x :=
      mul_le_mul_of_nonneg_right hlx hE0
    nlinarith
  have hc3 : 0 ≤ 2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4) := by positivity
  have hsum : ∑ n ∈ Icc 0 M, (n : ℝ) * primeWeight x n ^ 2 +
      ∑' n, ((n + (M + 1) : ℕ) : ℝ) * primeWeight x (n + (M + 1)) ^ 2 ≤
      (2 + 2 * psiLogConstant + (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4))) *
        x * (x * (Real.log x + 1) ^ 2) := by
    have hl1 : Real.log x ≤ (Real.log x + 1) ^ 2 := by nlinarith
    have hl2 : Real.log x + 1 ≤ (Real.log x + 1) ^ 2 := by nlinarith
    have hxx : x * x ^ (3 / 4 : ℝ) ≤ x * x := mul_le_mul_of_nonneg_left hx34 hx0.le
    have e1 : Real.log x * (x ^ 2 / 2 + 2 * x * psiError x) =
        x * (x * Real.log x / 2) + 2 * x * (Real.log x * psiError x) := by ring
    have h1 : x * (x * Real.log x / 2) ≤ x * (x * (Real.log x + 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hx0.le
      nlinarith
    have h2 : 2 * x * (Real.log x * psiError x) ≤
        2 * psiLogConstant * x * (x * (Real.log x + 1) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hKx (by positivity : (0 : ℝ) ≤ 2 * x)
      calc 2 * x * (Real.log x * psiError x) ≤ 2 * x * (psiLogConstant * x) := this
        _ = 2 * psiLogConstant * x * (x * 1) := by ring
        _ ≤ 2 * psiLogConstant * x * (x * (Real.log x + 1) ^ 2) := by gcongr
    have h3 : x ^ 2 * (Real.log x + 1) ≤ x * (x * (Real.log x + 1) ^ 2) := by
      rw [sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hx0.le
      exact mul_le_mul_of_nonneg_left hl2 hx0.le
    have h4 : (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)) * (x * x ^ (3 / 4 : ℝ)) ≤
        (2 * psiLogConstant + 2 * psiLogConstant / (2 - 3 / 4)) * x *
          (x * (Real.log x + 1) ^ 2) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc3
      nlinarith
    linarith
  rw [div_le_iff₀ hx0]
  have hfin := hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcst hx0.le) (by positivity))
  linarith

end B0095
