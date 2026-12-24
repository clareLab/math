module

public import B0095.SquareSum
public import B0095.ZeroCount
public import B0095.Reduction

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

def squareSumConstant : ℝ :=
  (primeSquareConstant + 1) / 8 + (logDerivLeftConstant + 1) / 4 +
    (logDerivLeftConstant + 1) ^ 2 / 8 + (1 + (logDerivLeftConstant + 1)) +
    (1 + (logDerivLeftConstant + 1)) * √(primeSquareConstant + 1) / 2

theorem sum_zeroWeight_sq_le_of_six_le {T a η : ℝ} (hT : 6 ≤ T) (ha0 : 0 < a) (ha1 : a < 1)
    (hη : 0 < η) :
    Real.pi / 2 * a ^ 2 * ∑ ρ ∈ (zetaZeros_finite T).toFinset, zeroWeight ρ ^ 2 ≤
      (1 + η) * (T * Real.log T / 4) * (a ^ 3 / 3 + a) +
        (2 * (1 + η) * T * squareSumConstant + 2 * (1 + 1 / η) * errorTerm T a ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hL1 := one_le_log_of_six_le hT
  have hl2 := log_add_le_log_add_one (by norm_num : (0 : ℝ) ≤ 2) hT0 (by linarith)
  have hC3 := primeSquareConstant_nonneg
  have hC1 := logDerivLeftConstant_nonneg
  have hΛ0 : 0 ≤ Real.log (T + 2) + logDerivLeftConstant := by
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    linarith
  have hΛ : Real.log (T + 2) + logDerivLeftConstant ≤ Real.log T + (logDerivLeftConstant + 1) := by
    linarith
  have hC₅0 : 0 ≤ logDerivLeftConstant + 1 := by linarith
  have hc₃0 : 0 ≤ primeSquareConstant + 1 := by linarith
  have hm := majorant_le_aux (E := errorTerm T a) hT0 hL1 hΛ0 hΛ hC₅0 hc₃0 ha0 ha1.le hη
  have h1 := fejerIntegral_le_majorant (by linarith : (1 : ℝ) < T) ha0 ha1.le hη
  unfold majorant at h1
  have h0 := fejerIntegral_ge T a
  unfold squareSumConstant
  linarith

theorem eventually_remainder_le {a η δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∀ᶠ T in atTop, 2 * (1 + η) * T * squareSumConstant + 2 * (1 + 1 / η) * errorTerm T a ^ 2 ≤
      T * Real.log T * δ := by
  set KA := 2 * (1 + η) * squareSumConstant + 6 * (1 + 1 / η) * remainderConstant with hKA
  set KB := 6 * (1 + 1 / η) * (4 * (meanValueConstant * primeMomentConstant / 4) +
    4 * truncationConstant) with hKB
  have hlim := tendsto_error_ratio KA KB (1 - a) (by linarith)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop 6] with T hg hT
  have hg2 : KA / Real.log T + KB * (Real.exp (-((1 - a) * Real.log T)) * Real.log T) < δ := hg
  have hT0 : 0 < T := by linarith
  have hL1 := one_le_log_of_six_le hT
  have he := errorTerm_sq_le hT ha0
  have hLinv : Real.log T * (Real.log T)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have e1 : T * Real.log T * (KA / Real.log T +
      KB * (Real.exp (-((1 - a) * Real.log T)) * Real.log T)) =
      T * KA + KB * (Real.exp (-((1 - a) * Real.log T)) * T) * Real.log T ^ 2 := by
    linear_combination T * KA * hLinv
  have h2 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * (1 + 1 / η))
  have hTL : 0 ≤ T * Real.log T := mul_nonneg hT0.le (by linarith)
  have hg' := mul_le_mul_of_nonneg_left hg2.le hTL
  rw [e1, hKA, hKB] at hg'
  linarith

theorem le_of_pi_mul_le {S T L a ε η R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε)
    (hTL : 0 ≤ T * L) (hη : η = ε * a / 4)
    (hS : Real.pi / 2 * a ^ 2 * S ≤ (1 + η) * (T * L / 4) * (a ^ 3 / 3 + a) + R)
    (hR : R ≤ T * L * (ε * a ^ 2 / 6)) :
    S ≤ (a / 3 + 1 / a + ε) * (T / (2 * Real.pi)) * L := by
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0.le ha1.le
  have hηa : η * (a ^ 3 / 3 + a) ≤ ε * a ^ 2 / 3 := by
    have e : η * (a ^ 3 / 3 + a) = ε * a ^ 2 / 3 - ε * a ^ 2 / 12 * (1 - a ^ 2) := by
      rw [hη]
      ring
    have h : 0 ≤ ε * a ^ 2 / 12 * (1 - a ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hηa' := mul_le_mul_of_nonneg_left hηa (div_nonneg hTL (by norm_num) : (0 : ℝ) ≤ T * L / 4)
  have hπ : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hainv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
  have htarget : Real.pi / 2 * a ^ 2 * ((a / 3 + 1 / a + ε) * (T / (2 * Real.pi)) * L) =
      T * L / 4 * (a ^ 3 / 3 + a) + ε * a ^ 2 * (T * L) / 4 := by
    linear_combination (T * L / 4 * (a ^ 3 / 3 + ε * a ^ 2 + a)) * hπ +
      (T * L / 4 * a * (Real.pi * Real.pi⁻¹)) * hainv
  have key : Real.pi / 2 * a ^ 2 * S ≤
      Real.pi / 2 * a ^ 2 * ((a / 3 + 1 / a + ε) * (T / (2 * Real.pi)) * L) := by
    rw [htarget]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

theorem eventually_sum_zeroWeight_sq_le {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∑ ρ ∈ (zetaZeros_finite T).toFinset, zeroWeight ρ ^ 2 ≤
      (a / 3 + 1 / a + ε) * (T / (2 * Real.pi)) * Real.log T := by
  have hη0 : 0 < ε * a / 4 := by positivity
  have hδ : 0 < ε * a ^ 2 / 6 := by positivity
  filter_upwards [eventually_remainder_le ha0.le ha1 hη0 hδ, eventually_ge_atTop 6] with T hR hT
  have hS := sum_zeroWeight_sq_le_of_six_le hT ha0 ha1 hη0
  have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  exact le_of_pi_mul_le ha0 ha1 hε hTL rfl hS hR

theorem sum_two_mul_sub_sq_le_card (T : ℝ) :
    ∑ ρ ∈ (zetaZeros_finite T).toFinset,
        (2 * (analyticOrderNatAt riemannZeta ρ : ℝ) - (analyticOrderNatAt riemannZeta ρ : ℝ) ^ 2) ≤
      (((zetaZeros_finite T).toFinset.filter
        fun ρ => analyticOrderNatAt riemannZeta ρ = 1).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hm := (Set.Finite.mem_toFinset _).mp hρ
  have hρ1 : ρ ≠ 1 := fun h => by
    have := hm.2.1
    rw [h, one_im] at this
    exact lt_irrefl _ this
  have h1 := one_le_analyticOrderNatAt_riemannZeta hρ1 hm.1
  split_ifs with h
  · rw [h]
    norm_num
  · have h2 : (2 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ := by
      exact_mod_cast (show 2 ≤ analyticOrderNatAt riemannZeta ρ by omega)
    push_cast
    nlinarith

theorem proportion_of_simple_zeta_zeros : ProportionOfSimpleZetaZeros := by
  intro κ hκ
  set d := 2 / 3 - κ with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set a := 2 / (2 + d) with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a < 1 := by
    rw [ha, div_lt_one (by linarith)]
    linarith
  have hε : 0 < d / 6 := by positivity
  filter_upwards [eventually_sum_zeroWeight_sq_le ha0 ha1 hε, eventually_zeroCount_ge hε,
    eventually_ge_atTop 1] with T h1 h2 hT
  rw [ncard_simple_eq]
  have hsum := sum_two_mul_sub_sq_le_card T
  have hw : ∀ ρ ∈ (zetaZeros_finite T).toFinset,
      zeroWeight ρ = (analyticOrderNatAt riemannZeta ρ : ℝ) := fun ρ hρ =>
    (zeroWeight_ne_zero_of_mem ((Set.Finite.mem_toFinset _).mp hρ)).symm
  have hsq : ∑ ρ ∈ (zetaZeros_finite T).toFinset, zeroWeight ρ ^ 2 =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hw ρ hρ]
  rw [hsq] at h1
  have hsplit : ∑ ρ ∈ (zetaZeros_finite T).toFinset,
      (2 * (analyticOrderNatAt riemannZeta ρ : ℝ) - (analyticOrderNatAt riemannZeta ρ : ℝ) ^ 2) =
      2 * zeroCount T - ∑ ρ ∈ (zetaZeros_finite T).toFinset,
        (analyticOrderNatAt riemannZeta ρ : ℝ) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hsplit] at hsum
  have hf : a / 3 + 1 / a ≤ 4 / 3 + d / 2 := by
    have h1a : 1 / a = 1 + d / 2 := by
      rw [ha, one_div_div]
      ring
    rw [h1a]
    linarith
  have hX : 0 ≤ T / (2 * Real.pi) * Real.log T := by
    have : 0 ≤ Real.log T := Real.log_nonneg hT
    positivity
  have hκ' : κ = 2 - 3 * (d / 6) - (4 / 3 + d / 2) := by rw [hd]; ring
  have h3 : (a / 3 + 1 / a) * (T / (2 * Real.pi) * Real.log T) ≤
      (4 / 3 + d / 2) * (T / (2 * Real.pi) * Real.log T) := mul_le_mul_of_nonneg_right hf hX
  rw [hκ']
  linarith

theorem multiple_zeros_at_simple_zeta_zeros : Statements.MultipleZerosAtSimpleZetaZeros :=
  multipleZerosAtSimpleZetaZeros_of_proportion selberg_function_with_zeta_zeros
    proportion_of_simple_zeta_zeros

end B0095
