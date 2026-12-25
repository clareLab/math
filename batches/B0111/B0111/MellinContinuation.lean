module

public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

namespace B0111

open Complex Filter Topology Asymptotics MeasureTheory Set

def partialSum (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k

def mellinPartialSum (c : ℕ → ℂ) (w : ℂ) : ℂ :=
  w * mellin (partialSum c) (-w)

theorem partialSum_eq_zero_of_lt_one (c : ℕ → ℂ) {t : ℝ} (ht : t < 1) : partialSum c t = 0 := by
  rw [partialSum, Nat.floor_eq_zero.mpr ht]
  simp

theorem measurable_partialSum (c : ℕ → ℂ) : Measurable (partialSum c) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, c k)).comp
    (Nat.measurable_floor (R := ℝ))

theorem locallyIntegrable_partialSum (c : ℕ → ℂ) : LocallyIntegrable (partialSum c) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 1 ⌊b⌋₊, ‖c k‖)
    hK.measure_lt_top.ne (measurable_partialSum c).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem hK.measurableSet fun t ht => ?_
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  exact Finset.Icc_subset_Icc_right (Nat.floor_le_floor (hb ht))

theorem isBigO_partialSum (c : ℕ → ℂ) {ε : ℝ} (hε : 0 < ε)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k) =O[atTop] fun n => (n : ℝ) ^ ε) :
    partialSum c =O[atTop] fun t => t ^ ε := by
  have h1 := hO.comp_tendsto (tendsto_nat_floor_atTop : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop)
  refine h1.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have h0 : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [Function.comp_apply, Real.norm_of_nonneg h0, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) ε)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) hε.le

theorem differentiableAt_mellinPartialSum (c : ℕ → ℂ)
    (hO : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k) =O[atTop] fun n => (n : ℝ) ^ ε)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (mellinPartialSum c) w := by
  have hm : DifferentiableAt ℂ (mellin (partialSum c)) (-w) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -(w.re / 2)) (b := -w.re - 1)
      ((locallyIntegrable_partialSum c).locallyIntegrableOn _) ?_ ?_ ?_ ?_
    · simpa only [neg_neg] using isBigO_partialSum c (half_pos hw) (hO _ (half_pos hw))
    · rw [Complex.neg_re]
      linarith
    · refine Asymptotics.IsBigO.congr' (Asymptotics.isBigO_zero _ _) ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact (partialSum_eq_zero_of_lt_one c ht.2).symm
    · rw [Complex.neg_re]
      linarith
  have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) w := differentiableAt_id.neg
  exact differentiableAt_id.mul (hm.comp w hneg)

theorem integral_Ioi_one_eq_mellin (c : ℕ → ℂ) (w : ℂ) :
    ∫ t in Ioi (1 : ℝ), partialSum c t * (t : ℂ) ^ (-(w + 1)) = mellin (partialSum c) (-w) := by
  rw [mellin]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (Ioi_subset_Ioi zero_le_one)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ring
  · have hne : ∀ᵐ t : ℝ, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t h1 ht
    have hlt : t < 1 := lt_of_le_of_ne (not_lt.mp ht.2) h1
    rw [partialSum_eq_zero_of_lt_one c hlt, smul_zero]

theorem LSeries_eq_mellinPartialSum (c : ℕ → ℂ) {B : ℝ}
    (hB : ∀ n : ℕ, ‖c n‖ ≤ B * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hO : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k) =O[atTop] fun n => (n : ℝ) ^ ε)
    {w : ℂ} (hw : 1 / 2 < w.re) : LSeries c w = mellinPartialSum c w := by
  have hS : LSeriesSummable c w := LSeriesSummable_of_le_const_mul_rpow hw
    ⟨B, fun n _ => by convert hB n using 3; norm_num⟩
  rw [LSeries_eq_mul_integral c (r := w.re / 2) (by linarith) (by linarith) hS
    (hO _ (by linarith)), mellinPartialSum, ← integral_Ioi_one_eq_mellin]
  rfl

end B0111
