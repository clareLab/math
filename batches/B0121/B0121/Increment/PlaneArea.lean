module

public import B0121.Statements.Main
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0121

open MeasureTheory Real Set
open scoped RealInnerProductSpace

theorem integral_one_sub_abs : ∫ a in (-1 : ℝ)..1, (1 - |a|) = 1 := by
  have hc : Continuous fun a : ℝ ↦ 1 - |a| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have e1 : ∫ a in (-1 : ℝ)..0, (1 - |a|) = ∫ a in (-1 : ℝ)..0, (1 + a) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ha
    show 1 - |a| = 1 + a
    rw [abs_of_nonpos ha.2]
    ring
  have e2 : ∫ a in (0 : ℝ)..1, (1 - |a|) = ∫ a in (0 : ℝ)..1, (1 - a) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ha
    show 1 - |a| = 1 - a
    rw [abs_of_nonneg ha.1]
  have i1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 0 :=
    continuous_const.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun a : ℝ ↦ a) volume (-1) 0 :=
    continuous_id.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun a : ℝ ↦ a) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [e1, e2, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i3 i4,
    integral_id, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  norm_num

theorem lintegral_one_sub_abs : ∫⁻ a : ℝ, ENNReal.ofReal (1 - |a|) = 1 := by
  have e : (fun a : ℝ ↦ ENNReal.ofReal (1 - |a|)) =
      (Icc (-1 : ℝ) 1).indicator fun a ↦ ENNReal.ofReal (1 - |a|) := by
    funext a
    by_cases ha : a ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha, ENNReal.ofReal_eq_zero]
      have h : 1 < |a| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ha
        rcases ha with h | h
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          exact h
      linarith
  rw [e, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_one_sub_abs, ENNReal.ofReal_one]
  · exact (by fun_prop : Continuous fun a : ℝ ↦ 1 - |a|).integrableOn_Icc
  · refine (ae_restrict_mem measurableSet_Icc).mono fun a ha ↦ ?_
    have h := abs_le.2 ⟨ha.1, ha.2⟩
    show (0 : ℝ) ≤ 1 - |a|
    linarith

theorem measurableSet_kite (t : ℝ) :
    MeasurableSet {q : ℝ × ℝ | |q.1| + max (t * q.2) (-(1 - t) * q.2) ≤ 1} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem volume_kite {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    volume {q : ℝ × ℝ | |q.1| + max (t * q.2) (-(1 - t) * q.2) ≤ 1} =
      ENNReal.ofReal (1 / t + 1 / (1 - t)) := by
  have h2 : 0 < 1 - t := by linarith
  have hc0 : 0 ≤ 1 / t + 1 / (1 - t) :=
    add_nonneg (one_div_nonneg.2 h0.le) (one_div_nonneg.2 h2.le)
  have hslice : ∀ a : ℝ,
      Prod.mk a ⁻¹' {q : ℝ × ℝ | |q.1| + max (t * q.2) (-(1 - t) * q.2) ≤ 1} =
        Icc (-(1 - |a|) / (1 - t)) ((1 - |a|) / t) := by
    intro a
    ext β
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
    rw [div_le_iff₀ h2, le_div_iff₀ h0]
    constructor
    · intro h
      have h3 := le_max_left (t * β) (-(1 - t) * β)
      have h4 := le_max_right (t * β) (-(1 - t) * β)
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      have h5 : max (t * β) (-(1 - t) * β) ≤ 1 - |a| := max_le (by linarith) (by linarith)
      linarith
  have e : ∀ a : ℝ, (1 - |a|) / t - -(1 - |a|) / (1 - t) =
      (1 / t + 1 / (1 - t)) * (1 - |a|) := by
    intro a
    field_simp
    ring
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_kite t)]
  simp_rw [hslice, Real.volume_Icc, e, ENNReal.ofReal_mul hc0]
  rw [lintegral_const_mul (f := fun a : ℝ ↦ ENNReal.ofReal (1 - |a|)) _
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun a : ℝ ↦ 1 - |a|)),
    lintegral_one_sub_abs, mul_one]

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  [MeasurableSpace L] [BorelSpace L]

theorem volume_setOf_inner_pair_mem (h2 : Module.finrank ℝ L = 2) (X Y : L)
    (hΛ : 0 < ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume {v : L | (⟪X, v⟫, ⟪Y, v⟫) ∈ S} =
      ENNReal.ofReal (√(‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2))⁻¹ * volume S := by
  set b : OrthonormalBasis (Fin 2) ℝ L := (stdOrthonormalBasis ℝ L).reindex (finCongr h2)
  have hin : ∀ u w : L, ⟪u, w⟫ = b.repr u 0 * b.repr w 0 + b.repr u 1 * b.repr w 1 := by
    intro u w
    rw [← b.repr.inner_map_map u w, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![b.repr X 0, b.repr X 1; b.repr Y 0, b.repr Y 1]
  have hdet : M.det = b.repr X 0 * b.repr Y 1 - b.repr X 1 * b.repr Y 0 :=
    Matrix.det_fin_two_of _ _ _ _
  have hsq : M.det ^ 2 = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2 := by
    rw [hdet, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hin X X, hin Y Y, hin X Y]
    ring
  have hne : M.det ≠ 0 := by
    intro h0
    rw [h0] at hsq
    linarith
  have habs : |M.det| = √(‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  have hΦ : MeasurePreserving (fun v : L ↦ WithLp.ofLp (b.repr v)) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 2)).comp b.measurePreserving_repr
  have hT : MeasurableSet (MeasurableEquiv.finTwoArrow ⁻¹' S : Set (Fin 2 → ℝ)) :=
    MeasurableEquiv.finTwoArrow.measurable hS
  have hset : {v : L | (⟪X, v⟫, ⟪Y, v⟫) ∈ S} = (fun v : L ↦ WithLp.ofLp (b.repr v)) ⁻¹'
      (Matrix.toLin' M ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹' S)) := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, Matrix.toLin'_apply]
    set w := WithLp.ofLp (b.repr v)
    have e : MeasurableEquiv.finTwoArrow (Matrix.mulVec M w) = (⟪X, v⟫, ⟪Y, v⟫) := by
      show (Matrix.mulVec M w 0, Matrix.mulVec M w 1) = _
      rw [hin X v, hin Y v]
      simp [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [e]
  rw [hset, hΦ.measure_preimage
      ((Matrix.toLin' M).continuous_of_finiteDimensional.measurable hT).nullMeasurableSet,
    Measure.addHaar_preimage_linearMap volume (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', (volume_preserving_finTwoArrow ℝ).measure_preimage hS.nullMeasurableSet,
    abs_inv, habs]

end B0121
