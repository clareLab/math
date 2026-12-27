module

public import B0172.Gaussian.Partition
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace

variable {n k : ℕ}

noncomputable def expectedMaximum [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))

def unitLists (n k : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {w | ∑ i, ‖w i‖ ^ 2 = 1}

section Duality

variable [NeZero k]

theorem maxInner_le_maxInner_add (w w' : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : maxInner w x ≤ maxInner w' x + ‖w - w'‖ * ‖x‖ := by
  refine maxInner_le fun i ↦ ?_
  have h1 : ⟪w i, x⟫ = ⟪w' i, x⟫ + ⟪(w - w') i, x⟫ := by
    rw [Pi.sub_apply, inner_sub_left]
    ring
  have h2 : ⟪(w - w') i, x⟫ ≤ ‖w - w'‖ * ‖x‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm (w - w') i) (norm_nonneg x))
  rw [h1]
  exact add_le_add (inner_le_maxInner w' x i) h2

omit [NeZero k] in
theorem integrable_norm_stdGaussian :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  integrable_id_stdGaussian.norm

theorem expectedMaximum_sub_le (w w' : Fin k → EuclideanSpace ℝ (Fin n)) :
    expectedMaximum w - expectedMaximum w' ≤
      ‖w - w'‖ * ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [expectedMaximum, expectedMaximum, ← integral_sub (integrable_maxInner w)
    (integrable_maxInner w'), ← integral_const_mul]
  refine integral_mono ((integrable_maxInner w).sub (integrable_maxInner w'))
    (integrable_norm_stdGaussian.const_mul _) fun x ↦ ?_
  have := maxInner_le_maxInner_add w w' x
  simp only
  linarith

theorem continuous_expectedMaximum :
    Continuous (expectedMaximum : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ) := by
  have hc : 0 ≤ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_nonneg fun x ↦ norm_nonneg x
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))))
    fun w w' ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hc, abs_le]
  have h1 := expectedMaximum_sub_le w w'
  have h2 := expectedMaximum_sub_le w' w
  rw [norm_sub_rev] at h2
  constructor <;> nlinarith

theorem maxInner_smul {c : ℝ} (hc : 0 ≤ c) (w : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : maxInner (c • w) x = c * maxInner w x := by
  refine le_antisymm (maxInner_le fun i ↦ ?_) ?_
  · rw [Pi.smul_apply, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_maxInner w x i) hc
  · obtain ⟨i, hi⟩ := exists_maxInner_eq w x
    rw [hi, ← real_inner_smul_left]
    exact inner_le_maxInner (c • w) x i

theorem expectedMaximum_smul {c : ℝ} (hc : 0 ≤ c) (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    expectedMaximum (c • w) = c * expectedMaximum w := by
  simp only [expectedMaximum, maxInner_smul hc, integral_const_mul]

theorem expectedMaximum_nonneg (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    0 ≤ expectedMaximum w := by
  have h := integral_mono (integrable_inner_stdGaussian (w 0)) (integrable_maxInner w)
    fun x ↦ inner_le_maxInner w x 0
  rw [integral_inner integrable_id_stdGaussian, integral_id_stdGaussian, inner_zero_right] at h
  exact h

omit [NeZero k] in
theorem isCompact_unitLists : IsCompact (unitLists n k) := by
  have hclosed : IsClosed {w : Fin k → EuclideanSpace ℝ (Fin n) | ∑ i, ‖w i‖ ^ 2 = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).norm.pow 2))
      continuous_const
  refine (isCompact_closedBall (0 : Fin k → EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
    hclosed fun w hw ↦ ?_
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have h : ‖w i‖ ^ 2 ≤ 1 :=
    calc ‖w i‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ ‖w j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
            (Finset.mem_univ i)
      _ = 1 := hw
  nlinarith [norm_nonneg (w i)]

theorem unitLists_nonempty (hn : 0 < n) : (unitLists n k).Nonempty := by
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun i ↦ if i = 0 then e else 0, ?_⟩
  simp [unitLists, apply_ite, he]

theorem exists_isMaxOn_expectedMaximum (hn : 0 < n) :
    ∃ w ∈ unitLists n k, IsMaxOn expectedMaximum (unitLists n k) w :=
  isCompact_unitLists.exists_isMaxOn (unitLists_nonempty hn)
    continuous_expectedMaximum.continuousOn

theorem sum_norm_moment_sq_le_expectedMaximum {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) :
    ∑ i, ‖moment (A i)‖ ^ 2 ≤ expectedMaximum fun i ↦ moment (A i) := by
  have h := sum_inner_moment_le hA fun i ↦ moment (A i)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

theorem sum_norm_moment_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {w : Fin k → EuclideanSpace ℝ (Fin n)}
    (hw : IsMaxOn expectedMaximum (unitLists n k) w) :
    ∑ i, ‖moment (A i)‖ ^ 2 ≤ expectedMaximum w ^ 2 := by
  set F := ∑ i, ‖moment (A i)‖ ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hF.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact sq_nonneg _
  set r := √F
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = F := Real.sq_sqrt hF
  set z : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i)
  have hmem : r⁻¹ • z ∈ unitLists n k := by
    change ∑ i, ‖r⁻¹ • z i‖ ^ 2 = 1
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [← Finset.mul_sum, inv_pow, hr2]
    exact inv_mul_cancel₀ hpos.ne'
  have hz : z = r • r⁻¹ • z := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h1 : F ≤ expectedMaximum z := sum_norm_moment_sq_le_expectedMaximum hA
  rw [hz, expectedMaximum_smul hr.le] at h1
  have h2 : expectedMaximum (r⁻¹ • z) ≤ expectedMaximum w := hw hmem
  have h3 : r ≤ expectedMaximum w := by
    rw [← hr2] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
  rw [← hr2]
  exact pow_le_pow_left₀ hr.le h3 2

omit [NeZero k] in
theorem sum_inner_le_sqrt (a b : Fin k → EuclideanSpace ℝ (Fin n))
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) : ∑ i, ⟪a i, b i⟫ ≤ √(∑ i, ‖b i‖ ^ 2) := by
  set F := ∑ i, ‖b i‖ ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hF.eq_or_lt with h0 | hpos
  · have hb : ∀ i, b i = 0 := fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖b j‖).1 h0.symm i
        (Finset.mem_univ i)
      simpa using this
    simp only [hb, inner_zero_right, Finset.sum_const_zero]
    exact Real.sqrt_nonneg _
  set t := √F
  have ht : 0 < t := Real.sqrt_pos.2 hpos
  have ht2 : t ^ 2 = F := Real.sq_sqrt hF
  have hi : ∀ i, ⟪a i, b i⟫ ≤ (t * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / t) / 2 := fun i ↦ by
    have h := real_inner_le_norm (a i) (b i)
    have e : (t * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / t) / 2 - ‖a i‖ * ‖b i‖ =
        (t * ‖a i‖ - ‖b i‖) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (t * ‖a i‖ - ‖b i‖) ^ 2 / (2 * t) := by positivity
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ha]
  change (t * 1 + F / t) / 2 = t
  have e : F / t = t := by rw [← ht2, pow_two, mul_div_assoc, div_self ht.ne', mul_one]
  rw [e, mul_one]
  ring

theorem expectedMaximum_sq_le_of_injective {w : Fin k → EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitLists n k) (hinj : Function.Injective w) :
    expectedMaximum w ^ 2 ≤ ∑ i, ‖moment (scoreCell w Finset.univ i)‖ ^ 2 := by
  have h := sum_inner_moment_scoreCell hinj
  have h2 : ∑ i, ⟪w i, moment (scoreCell w Finset.univ i)⟫ ≤
      √(∑ i, ‖moment (scoreCell w Finset.univ i)‖ ^ 2) := sum_inner_le_sqrt w _ hw
  rw [h] at h2
  have h0 := expectedMaximum_nonneg w
  calc expectedMaximum w ^ 2 ≤ √(∑ i, ‖moment (scoreCell w Finset.univ i)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ h0 h2 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

end Duality

end B0172
