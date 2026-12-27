module

public import B0142.Expansion.Limits

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → EuclideanSpace ℝ (Fin d)}

theorem abs_integral_sq_sub_le (hb : ∀ ω, ‖W ω‖ ≤ 2) (y : EuclideanSpace ℝ (Fin d)) :
    |2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P| ≤ 2 * ‖y‖ ^ 2 + 2 := by
  have hbd : ∀ ω, ‖⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2‖ ≤ 4 * ‖y‖ ^ 2 + 4 := fun ω ↦ by
    have h1 := abs_inner_le_two_mul hb y ω
    have hA2 : ⟪W ω, y⟫ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
      nlinarith [abs_mul_abs_self ⟪W ω, y⟫, mul_self_le_mul_self (abs_nonneg _) h1]
    have hB4 : ‖W ω‖ ^ 2 ≤ 4 := by nlinarith [hb ω, norm_nonneg (W ω)]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪W ω, y⟫, sq_nonneg ‖W ω‖]
  have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hbd)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith

theorem envelope_sq (r : ℝ) :
    ((1 + r) ^ 3 * exp (2 * r)) ^ 2 = (1 + r) ^ 6 * exp (4 * r) := by
  rw [mul_pow, ← exp_nat_mul]
  ring_nf

theorem tendsto_marginalDensity_sub_div (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ (marginalDensity P (fun ω ↦ t • W ω) y - 1) / t ^ 2) (𝓝[>] 0)
      (𝓝 (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P)) := by
  set K := (2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2) with hK
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hz : Tendsto (fun t ↦ t * K) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const K
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hz)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t htt
  obtain ⟨ht0, ht1⟩ := htt
  have h1 := abs_marginalDensity_smul_sub_le (P := P) hW hb h0 ht0.le ht1.le y
  have ht2 : 0 < t ^ 2 := by positivity
  have e : (marginalDensity P (fun ω ↦ t • W ω) y - 1) / t ^ 2 -
      2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P =
        (marginalDensity P (fun ω ↦ t • W ω) y - 1 -
          t ^ 2 * (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P)) / t ^ 2 := by
    field_simp
  rw [norm_norm, e, Real.norm_eq_abs, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  calc _ ≤ t ^ 3 * K := h1
    _ = t * K * t ^ 2 := by ring

theorem tendsto_integral_div_pow_four {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ0 : ∀ s, 1 / 2 ≤ s → 0 ≤ ψ s ∧ ψ s ≤ 2 * (s - 1) ^ 2)
    (hψ : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2) (h0 : ∫ ω, W ω ∂P = 0) :
    Tendsto (fun t ↦ (∫ y, ψ (marginalDensity P (fun ω ↦ t • W ω) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / t ^ 4) (𝓝[>] 0)
      (𝓝 (∫ y, (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P) ^ 2 / 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hfun : (fun t ↦ (∫ y, ψ (marginalDensity P (fun ω ↦ t • W ω) y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / t ^ 4) =
        fun t ↦ ∫ y, ψ (marginalDensity P (fun ω ↦ t • W ω) y) / t ^ 4
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    funext fun t ↦ (integral_div _ _).symm
  rw [hfun]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ 9800 * ((1 + ‖y‖) ^ 6 * exp (4 * ‖y‖))) ?_ ?_
    ((integrable_one_add_pow_mul_exp 6 4).const_mul 9800) ?_
  · exact Eventually.of_forall fun t ↦
      ((hψm.comp (measurable_marginalDensity (hW.const_smul t))).div_const _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t htt
    refine ae_of_all _ fun y ↦ ?_
    obtain ⟨ht0, ht1⟩ := htt
    have h1 := abs_marginalDensity_smul_sub_le (P := P) hW hb h0 ht0.le (by linarith) y
    have hlow := one_sub_le_marginalDensity_smul (P := P) hW hb h0 t y
    have hU := abs_integral_sq_sub_le (P := P) hb y
    have hE := cubic_le_envelope (norm_nonneg y)
    set S := marginalDensity P (fun ω ↦ t • W ω) y
    set U := 2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P
    set E := (1 + ‖y‖) ^ 3 * exp (2 * ‖y‖)
    have hE0 : 0 ≤ E := by positivity
    have ht2 : 0 < t ^ 2 := by positivity
    have hS2 : 1 / 2 ≤ S := by nlinarith
    have hdev : |S - 1| ≤ t ^ 2 * (70 * E) := by
      have h3 : |S - 1| ≤ |S - 1 - t ^ 2 * U| + t ^ 2 * |U| := by
        have := abs_add_le (S - 1 - t ^ 2 * U) (t ^ 2 * U)
        rw [sub_add_cancel, abs_mul, abs_of_pos ht2] at this
        exact this
      have h4 : t ^ 3 ≤ t ^ 2 := by nlinarith
      have hK0 : 0 ≤ (2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2) := by positivity
      have h5 : t ^ 3 * ((2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2)) ≤
          t ^ 2 * ((2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2)) :=
        mul_le_mul_of_nonneg_right h4 hK0
      have h6 : t ^ 2 * (|U| + ((2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2))) ≤
          t ^ 2 * (70 * E) := mul_le_mul_of_nonneg_left (by linarith) ht2.le
      nlinarith
    obtain ⟨hψa, hψb⟩ := hψ0 S hS2
    have ht4 : 0 < t ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hψa, abs_of_pos ht4, div_le_iff₀ ht4,
      ← envelope_sq]
    have h7 : (S - 1) ^ 2 ≤ (t ^ 2 * (70 * E)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdev 2
    calc ψ S ≤ 2 * (S - 1) ^ 2 := hψb
      _ ≤ 2 * (t ^ 2 * (70 * E)) ^ 2 := by linarith
      _ = 9800 * E ^ 2 * t ^ 4 := by ring
  · refine ae_of_all _ fun y ↦ ?_
    have hu := tendsto_marginalDensity_sub_div (P := P) hW hb h0 y
    refine (tendsto_div_pow_four hψ hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    congr 2
    field_simp
    ring

theorem tendsto_marginalDensity_smul (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ marginalDensity P (fun ω ↦ t • W ω) y) (𝓝[>] 0) (𝓝 1) := by
  have hu := tendsto_marginalDensity_sub_div (P := P) hW hb h0 y
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h : Tendsto (fun t ↦ 1 + t ^ 2 * ((marginalDensity P (fun ω ↦ t • W ω) y - 1) / t ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    convert ((ht.pow 2).mul hu).const_add 1 using 2
    simp
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  field_simp
  ring

theorem tendsto_likelihood_smul_div (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ (∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) / t) (𝓝[>] 0)
      (𝓝 (∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P)) := by
  set K := 2 * ((2 * ‖y‖ + 2) ^ 2 * exp (2 * ‖y‖ + 2)) + 4 with hK
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hz : Tendsto (fun t ↦ t * K) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const K
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hz)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t htt
  obtain ⟨ht0, ht1⟩ := htt
  have h1 := abs_likelihood_smul_sub_le (P := P) hW hb h0 ht0.le ht1.le he y
  have e : (∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) / t -
      ∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P =
        ((∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) -
          t * ∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P) / t := by
    field_simp
  rw [norm_norm, e, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  calc _ ≤ t ^ 2 * K := h1
    _ = t * K * t := by ring

theorem tendsto_integral_sq_div (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1) :
    Tendsto (fun t ↦ (∫ y, (∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) ^ 2 /
        marginalDensity P (fun ω ↦ t • W ω) y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∫ y, (∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hfun : (fun t ↦ (∫ y, (∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) ^ 2 /
      marginalDensity P (fun ω ↦ t • W ω) y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / t ^ 2) =
        fun t ↦ ∫ y, (∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P) ^ 2 /
          marginalDensity P (fun ω ↦ t • W ω) y / t ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    funext fun t ↦ (integral_div _ _).symm
  rw [hfun]
  have ha : Measurable fun ω ↦ ⟪e, W ω⟫ := measurable_const.inner hW
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ 10368 * ((1 + ‖y‖) ^ 6 * exp (4 * ‖y‖))) ?_ ?_
    ((integrable_one_add_pow_mul_exp 6 4).const_mul 10368) ?_
  · exact Eventually.of_forall fun t ↦
      ((((measurable_likelihood (hW.const_smul t) ha).pow_const 2).div
        (measurable_marginalDensity (hW.const_smul t))).div_const _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t htt
    refine ae_of_all _ fun y ↦ ?_
    obtain ⟨ht0, ht1⟩ := htt
    have h1 := abs_likelihood_smul_sub_le (P := P) hW hb h0 ht0.le (by linarith) he y
    have hlow := one_sub_le_marginalDensity_smul (P := P) hW hb h0 t y
    have hE := square_le_envelope (norm_nonneg y)
    have ha1 : ∀ ω, |⟪e, W ω⟫| ≤ 2 := fun ω ↦ by
      have h := abs_real_inner_le_norm e (W ω)
      nlinarith [hb ω, norm_nonneg e, norm_nonneg (W ω)]
    have ha2 : ∀ ω, ‖⟪e, W ω⟫ * ⟪W ω, y⟫‖ ≤ 2 * (2 * ‖y‖) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ha1 ω) (abs_inner_le_two_mul hb y ω) (abs_nonneg _) (by norm_num)
    have hL : |∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P| ≤ 4 * ‖y‖ := by
      have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ ha2)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      linarith
    set S := marginalDensity P (fun ω ↦ t • W ω) y
    set N := ∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P
    set L := ∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P
    set E := (1 + ‖y‖) ^ 3 * exp (2 * ‖y‖)
    set K := 2 * ((2 * ‖y‖ + 2) ^ 2 * exp (2 * ‖y‖ + 2)) + 4
    have hS2 : 1 / 2 ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    have hK0 : 0 ≤ K := by positivity
    have hNt : |N| ≤ t * (72 * E) := by
      have h3 : |N| ≤ |N - t * L| + t * |L| := by
        have := abs_add_le (N - t * L) (t * L)
        rw [sub_add_cancel, abs_mul, abs_of_pos ht0] at this
        exact this
      have h4 : t ^ 2 * K ≤ t * K := mul_le_mul_of_nonneg_right (by nlinarith) hK0
      have h5 : t * (4 * ‖y‖ + K) ≤ t * (72 * E) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
      nlinarith
    have ht2 : 0 < t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg (sq_nonneg N), abs_of_pos hS0,
      abs_of_pos ht2, ← envelope_sq]
    have h6 : N ^ 2 ≤ (t * (72 * E)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hNt 2
    rw [div_div, div_le_iff₀ (mul_pos hS0 ht2)]
    have hE0 : 0 ≤ E := by positivity
    calc N ^ 2 ≤ (t * (72 * E)) ^ 2 := h6
      _ = 5184 * E ^ 2 * t ^ 2 := by ring
      _ ≤ 10368 * E ^ 2 * (S * t ^ 2) := by nlinarith [sq_nonneg E]
  · refine ae_of_all _ fun y ↦ ?_
    have hN := tendsto_likelihood_smul_div (P := P) hW hb h0 he y
    have hS := tendsto_marginalDensity_smul (P := P) hW hb h0 y
    have h := (hN.pow 2).div hS one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    simp only [Pi.div_apply]
    field_simp

end B0142
