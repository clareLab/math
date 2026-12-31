module

public import B0197.Approximation.RectangleLift
public import B0197.Approximation.Average
public import B0197.Profile.CutOff

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {l : ℕ} [Fact (0 < l)]

def bumpProfile (ρ : ℝ) (u : Heis l) : ℝ := max 0 (ρ - heisDist 1 u)

theorem continuous_bumpProfile (ρ : ℝ) : Continuous (bumpProfile (l := l) ρ) :=
  continuous_const.max (continuous_const.sub continuous_heisDist_one)

omit [Fact (0 < l)] in
theorem bumpProfile_nonneg (ρ : ℝ) (u : Heis l) : 0 ≤ bumpProfile ρ u := le_max_left _ _

omit [Fact (0 < l)] in
theorem bumpProfile_le (ρ : ℝ) (u : Heis l) : bumpProfile ρ u ≤ max ρ 0 := by
  refine max_le (le_max_right _ _) ((sub_le_self _ (heisDist_nonneg 1 u)).trans (le_max_left _ _))

omit [Fact (0 < l)] in
theorem bumpProfile_eq_zero {ρ : ℝ} {u : Heis l} (hu : ρ ≤ heisDist 1 u) : bumpProfile ρ u = 0 :=
  max_eq_left (by linarith)

theorem hasCompactSupport_bumpProfile (ρ : ℝ) : HasCompactSupport (bumpProfile (l := l) ρ) :=
  HasCompactSupport.intro (isCompact_closedBall_one ρ) fun u hu => by
    refine bumpProfile_eq_zero ?_
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hu
    exact hu.le

theorem integral_bumpProfile_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < ∫ u, bumpProfile (l := l) ρ u := by
  have hint := (continuous_bumpProfile (l := l) ρ).integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_bumpProfile ρ)
  rw [integral_pos_iff_support_of_nonneg (bumpProfile_nonneg ρ) hint]
  have hsub : closedBall (1 : Heis l) (ρ / 2) ⊆ Function.support (bumpProfile ρ) := by
    intro u hu
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at hu
    rw [Function.mem_support, bumpProfile]
    exact (lt_max_of_lt_right (by linarith)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [volume_closedBall_eq (by positivity)]
  refine ENNReal.mul_pos (by simp [hρ]) ?_
  have h := volume_closedBall_one_pos (k := l)
  exact (ENNReal.toReal_pos_iff.1 h).1.ne'

def averagingKernel (ρ : ℝ) (u : Heis l) : ℝ :=
  (∫ v, bumpProfile (l := l) ρ v)⁻¹ * bumpProfile ρ u

theorem continuous_averagingKernel (ρ : ℝ) : Continuous (averagingKernel (l := l) ρ) :=
  continuous_const.mul (continuous_bumpProfile ρ)

theorem hasCompactSupport_averagingKernel (ρ : ℝ) :
    HasCompactSupport (averagingKernel (l := l) ρ) :=
  (hasCompactSupport_bumpProfile ρ).mul_left

theorem averagingKernel_nonneg {ρ : ℝ} (hρ : 0 < ρ) (u : Heis l) : 0 ≤ averagingKernel ρ u :=
  mul_nonneg (inv_nonneg.2 (integral_bumpProfile_pos hρ).le) (bumpProfile_nonneg ρ u)

theorem integral_averagingKernel {ρ : ℝ} (hρ : 0 < ρ) : ∫ u, averagingKernel (l := l) ρ u = 1 := by
  simp only [averagingKernel]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_bumpProfile_pos hρ).ne']

omit [Fact (0 < l)] in
theorem averagingKernel_ne_zero {ρ : ℝ} {u : Heis l} (hu : averagingKernel ρ u ≠ 0) :
    heisDist 1 u ≤ ρ := by
  by_contra h
  exact hu (by rw [averagingKernel, bumpProfile_eq_zero (not_le.1 h).le, mul_zero])

theorem mem_tsupport_averagingKernel {ρ : ℝ} {u : Heis l} (hu : u ∈ tsupport (averagingKernel ρ)) :
    heisDist 1 u ≤ ρ := by
  have hsub : Function.support (averagingKernel (l := l) ρ) ⊆ closedBall 1 ρ := fun v hv => by
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
    exact averagingKernel_ne_zero hv
  have h := closure_minimal hsub isClosed_closedBall hu
  rwa [mem_closedBall, dist_eq_heisDist, heisDist_comm] at h

theorem abs_averagingKernel_le {ρ : ℝ} (hρ : 0 < ρ) (u : Heis l) :
    |averagingKernel ρ u| ≤ (∫ v, bumpProfile (l := l) ρ v)⁻¹ * ρ := by
  rw [abs_of_nonneg (averagingKernel_nonneg hρ u), averagingKernel]
  refine mul_le_mul_of_nonneg_left ((bumpProfile_le ρ u).trans (max_le le_rfl hρ.le))
    (inv_nonneg.2 (integral_bumpProfile_pos hρ).le)

def stepLength (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, horizNorm (p j)

omit [Fact (0 < l)] in
theorem stepLength_nonneg (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) : 0 ≤ stepLength p N :=
  Finset.sum_nonneg fun j _ => horizNorm_nonneg (p j)

theorem rectangleWeight_eq_zero {ζ : Heis l → ℝ} {ρ : ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ)
    (i : Fin l ⊕ Fin l) {g : Heis l} (hg : t * (ρ + 2 * stepLength p N) < heisDist g₀ g) :
    rectangleWeight ζ g₀ t p N i g = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjN := Finset.mem_range.1 hj
  have h1 : heisDist 1 (stepPoint p j) ≤ stepLength p N :=
    (heisDist_one_stepPoint_le Fact.out p j).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hjN.le) fun i _ _ => horizNorm_nonneg (p i))
  have h2 : horizNorm (p j) ≤ stepLength p N :=
    Finset.single_le_sum (f := fun i => horizNorm (p i)) (fun i _ => horizNorm_nonneg (p i)) hj
  rw [sideWeight_eq_zero hζ g₀ ht _ _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (by linarith) ht.le) hg), mul_zero]

omit [Fact (0 < l)] in
theorem abs_rectangleWeight_le {ζ : Heis l → ℝ} {B : ℝ} (hB : ∀ u, |ζ u| ≤ B) (g₀ : Heis l)
    {t : ℝ} (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l)
    (g : Heis l) :
    |rectangleWeight ζ g₀ t p N i g| ≤ stepLength p N * ((t ^ (2 * l + 2))⁻¹ * B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [stepLength, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_horizCoord_le _ i) (abs_sideWeight_le hB g₀ ht _ _ g) (abs_nonneg _)
    (horizNorm_nonneg _)

omit [Fact (0 < l)] in
theorem continuous_rectangleWeight {ζ : Heis l → ℝ} (hζ : Continuous ζ) (g₀ : Heis l) (t : ℝ)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) :
    Continuous (rectangleWeight ζ g₀ t p N i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sideWeight hζ g₀ t _ _)

theorem hasCompactSupport_rectangleWeight {ζ : Heis l → ℝ} {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) :
    HasCompactSupport (rectangleWeight ζ g₀ t p N i) :=
  HasCompactSupport.intro (isCompact_closedBall g₀ (t * (ρ + 2 * stepLength p N))) fun g hg => by
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hg
    exact rectangleWeight_eq_zero hζ g₀ ht p N i hg

def rectangleField {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) : C₀(Heis l, ℝ) where
  toFun := rectangleWeight ζ g₀ t p N i
  continuous_toFun := continuous_rectangleWeight hζc g₀ t p N i
  zero_at_infty' := (hasCompactSupport_rectangleWeight hζ g₀ ht p N i).is_zero_at_infty

theorem rectangleField_apply {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) (g : Heis l) :
    rectangleField hζc hζ g₀ ht p N i g = rectangleWeight ζ g₀ t p N i g := rfl

omit [Fact (0 < l)] in
theorem horizCoord_sum_range (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) :
    horizCoord (∑ j ∈ Finset.range N, p j) i = ∑ j ∈ Finset.range N, horizCoord (p j) i := by
  induction N with
  | zero => simp [horizCoord_zero]
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, horizCoord_add, ih]

theorem integrable_sideWeight {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (c : Heis l)
    (q : (Fin l → ℝ) × (Fin l → ℝ)) : Integrable (sideWeight ζ g₀ t c q) :=
  (continuous_sideWeight hζc g₀ t c q).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall g₀ (t * (ρ + heisDist 1 c + horizNorm q)))
      fun g hg => by
        rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hg
        exact sideWeight_eq_zero hζ g₀ ht c q hg)

theorem integral_rectangleWeight {ζ : Heis l → ℝ} (hζc : Continuous ζ)
    (hζs : HasCompactSupport ζ) {ρ : ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ)
    (i : Fin l ⊕ Fin l) :
    ∫ g, rectangleWeight ζ g₀ t p N i g =
      horizCoord (∑ j ∈ Finset.range N, p j) i * ∫ u, ζ u := by
  simp only [rectangleWeight]
  rw [integral_finsetSum _ fun j _ => (integrable_sideWeight hζc hζ g₀ ht _ _).const_mul _]
  simp_rw [integral_const_mul, integral_sideWeight hζc hζs g₀ _ ht]
  rw [← Finset.sum_mul, horizCoord_sum_range]

theorem integral_abs_rectangleWeight_le {ζ : Heis l → ℝ} (hζc : Continuous ζ)
    (hζs : HasCompactSupport ζ) {ρ : ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (hζ0 : ∀ u, 0 ≤ ζ u) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l) :
    ∫ g, |rectangleWeight ζ g₀ t p N i g| ≤ stepLength p N * ∫ u, ζ u := by
  have hint : ∀ j, Integrable fun g =>
      horizNorm (p j) * sideWeight ζ g₀ t (stepPoint p j) (p j) g :=
    fun j => (integrable_sideWeight hζc hζ g₀ ht _ _).const_mul _
  calc ∫ g, |rectangleWeight ζ g₀ t p N i g| ≤
        ∫ g, ∑ j ∈ Finset.range N, horizNorm (p j) * sideWeight ζ g₀ t (stepPoint p j) (p j) g := by
        refine integral_mono ((continuous_rectangleWeight hζc g₀ t p N i)
          |>.integrable_of_hasCompactSupport
          (hasCompactSupport_rectangleWeight hζ g₀ ht p N i)).abs
          (integrable_finsetSum _ fun j _ => hint j) fun g => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (sideWeight_nonneg hζ0 g₀ ht _ _ g)]
        exact mul_le_mul_of_nonneg_right (abs_horizCoord_le _ i)
          (sideWeight_nonneg hζ0 g₀ ht _ _ g)
    _ = stepLength p N * ∫ u, ζ u := by
        rw [integral_finsetSum _ fun j _ => hint j, stepLength, Finset.sum_mul]
        simp_rw [integral_const_mul, integral_sideWeight hζc hζs g₀ _ ht]

theorem abs_rectangleWeight_le_indicator {ζ : Heis l → ℝ} {ρ B : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (hB : ∀ u, |ζ u| ≤ B) (g₀ : Heis l) {t : ℝ}
    (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (i : Fin l ⊕ Fin l)
    (hρ : 0 < ρ + 2 * stepLength p N) (g : Heis l) :
    |rectangleWeight ζ g₀ t p N i g| ≤
      stepLength p N * B * (ρ + 2 * stepLength p N) ^ (2 * l + 2) /
        (t * (ρ + 2 * stepLength p N)) ^ (2 * l + 2) *
          (closedBall g₀ (t * (ρ + 2 * stepLength p N))).indicator 1 g := by
  set ρ' := ρ + 2 * stepLength p N
  by_cases hg : g ∈ closedBall g₀ (t * ρ')
  · rw [indicator_of_mem hg, Pi.one_apply, mul_one]
    have ht0 : t ≠ 0 := ht.ne'
    have hρ0 : ρ' ≠ 0 := hρ.ne'
    have he : stepLength p N * B * ρ' ^ (2 * l + 2) / (t * ρ') ^ (2 * l + 2) =
        stepLength p N * ((t ^ (2 * l + 2))⁻¹ * B) := by
      rw [mul_pow]
      field_simp
    rw [he]
    exact abs_rectangleWeight_le hB g₀ ht p N i g
  · rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hg
    rw [rectangleWeight_eq_zero hζ g₀ ht p N i hg, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (stepLength_nonneg p N)
      ((abs_nonneg _).trans (hB 1))) (by positivity)) (by positivity))
      (indicator_nonneg (fun _ _ => zero_le_one) g)

end

end B0197
