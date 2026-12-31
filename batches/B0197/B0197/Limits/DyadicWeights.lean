module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

def coordinateCLM (m : ℕ) : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun x => x m, fun x y => by simp⟩, fun c x => by simp⟩ 1 fun x => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x m

theorem coordinateCLM_apply (m : ℕ) (x : lp (fun _ : ℕ => ℝ) 2) : coordinateCLM m x = x m := rfl

def singleLinear (m : ℕ) : ℝ →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  toFun a := lp.single 2 m a
  map_add' a b := lp.single_add (E := fun _ : ℕ => ℝ) 2 m a b
  map_smul' c a := lp.single_smul (E := fun _ : ℕ => ℝ) 2 m c a

def singleCLM (m : ℕ) : ℝ →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  (singleLinear m).mkContinuous 1 fun a => by
    rw [one_mul]
    exact (lp.norm_single (E := fun _ : ℕ => ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) m a).le

theorem singleCLM_apply (m : ℕ) (a : ℝ) : singleCLM m a = lp.single 2 m a := rfl

theorem sum_quarter_le (s : Finset ℕ) : ∑ m ∈ s, (1 / 4 : ℝ) ^ m ≤ 4 / 3 := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  refine (hs.sum_le_tsum s (fun _ _ => by positivity)).trans (le_of_eq ?_)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable {α : Type*} {F : ℕ → α → ℝ} {M : ℝ}

theorem norm_weighted_sq_le (hF : ∀ m x, |F m x| ≤ M) (x : α) (m : ℕ) :
    ‖(1 / 2 : ℝ) ^ m * F m x‖ ^ (2 : ℝ≥0∞).toReal ≤ M ^ 2 * (1 / 4 : ℝ) ^ m := by
  have h4 : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m), h4, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hF m x) 2) (by positivity)

theorem sum_weighted_sq_le (hF : ∀ m x, |F m x| ≤ M) (x : α) (s : Finset ℕ) :
    ∑ m ∈ s, ‖(1 / 2 : ℝ) ^ m * F m x‖ ^ (2 : ℝ≥0∞).toReal ≤ M ^ 2 * (4 / 3) := by
  refine (Finset.sum_le_sum fun m _ => norm_weighted_sq_le hF x m).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_quarter_le s) (sq_nonneg M)

def weightedSeq (F : ℕ → α → ℝ) {M : ℝ} (hF : ∀ m x, |F m x| ≤ M) (x : α) :
    lp (fun _ : ℕ => ℝ) 2 :=
  ⟨fun m => (1 / 2 : ℝ) ^ m * F m x, memℓp_gen' (sum_weighted_sq_le hF x)⟩

theorem weightedSeq_apply (hF : ∀ m x, |F m x| ≤ M) (x : α) (m : ℕ) :
    weightedSeq F hF x m = (1 / 2 : ℝ) ^ m * F m x := rfl

theorem norm_weightedSeq_le (hF : ∀ m x, |F m x| ≤ M) (hM : 0 ≤ M) (x : α) :
    ‖weightedSeq F hF x‖ ≤ 2 * M := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => ?_
  refine (sum_weighted_sq_le hF x s).trans ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two]
  nlinarith [sq_nonneg M]

theorem stronglyMeasurable_weightedSeq [MeasurableSpace α] (hFm : ∀ m, StronglyMeasurable (F m))
    (hF : ∀ m x, |F m x| ≤ M) : StronglyMeasurable (weightedSeq F hF) := by
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n x => ∑ m ∈ Finset.range n, singleCLM m ((1 / 2 : ℝ) ^ m * F m x))
    (fun n => ?_) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun m _ =>
      (singleCLM m).continuous.comp_stronglyMeasurable ((hFm m).const_mul _)
  · refine tendsto_pi_nhds.2 fun x => ?_
    have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (weightedSeq F hF x)).tendsto_sum_nat
    simp only [weightedSeq_apply] at h
    simpa only [singleCLM_apply] using h

theorem abs_setIntegral_mul_le [MeasurableSpace α] (hFm : ∀ m, StronglyMeasurable (F m))
    (hF : ∀ m x, |F m x| ≤ M)
    (hM : 0 ≤ M) (μ : Measure α) {B : Set α} (hB : μ B ≠ ⊤) {φ : α → ℝ}
    (hφ : StronglyMeasurable φ) {Cφ : ℝ} (hφb : ∀ x, |φ x| ≤ Cφ) (m : ℕ) :
    |∫ x in B, φ x * F m x ∂μ| ≤ 2 ^ m * ‖∫ x in B, φ x • weightedSeq F hF x ∂μ‖ := by
  have := isFiniteMeasure_restrict.2 hB
  have hint : Integrable (fun x => φ x • weightedSeq F hF x) (μ.restrict B) :=
    Integrable.of_bound (hφ.smul (stronglyMeasurable_weightedSeq hFm hF)).aestronglyMeasurable
      (Cφ * (2 * M)) (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hφb x) (norm_weightedSeq_le hF hM x) (norm_nonneg _)
          ((abs_nonneg _).trans (hφb x)))
  have hval : (∫ x in B, φ x • weightedSeq F hF x ∂μ) m =
      (1 / 2 : ℝ) ^ m * ∫ x in B, φ x * F m x ∂μ := by
    rw [← coordinateCLM_apply, ← (coordinateCLM m).integral_comp_comm hint, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show coordinateCLM m (φ x • weightedSeq F hF x) = (1 / 2) ^ m * (φ x * F m x)
    rw [coordinateCLM_apply, lp.coeFn_smul, Pi.smul_apply, weightedSeq_apply, smul_eq_mul]
    ring
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (∫ x in B, φ x • weightedSeq F hF x ∂μ) m
  rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ m)] at hle
  have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc |∫ x in B, φ x * F m x ∂μ| = 2 ^ m * ((1 / 2) ^ m * |∫ x in B, φ x * F m x ∂μ|) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ m * ‖∫ x in B, φ x • weightedSeq F hF x ∂μ‖ :=
        mul_le_mul_of_nonneg_left hle (by positivity)

end

end B0197
