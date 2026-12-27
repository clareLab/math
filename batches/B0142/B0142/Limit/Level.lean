module

public import B0142.Limit.Truncation

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {S : α → ℝ}
  {ψ : ℝ → ℝ} {τ : ℝ}

omit [IsProbabilityMeasure μ] in
theorem integral_sq_deviation_le (hS : ∀ x, 0 < S x) (hSm : Measurable S)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (S x)) μ) (hτ : 0 < τ) (hJ : ∫ x, ψ (S x) ∂μ = τ ^ 4) :
    Integrable (fun x ↦ ((min (S x) 2 - 1) / τ ^ 2) ^ 2) μ ∧
      ∫ x, ((min (S x) 2 - 1) / τ ^ 2) ^ 2 ∂μ ≤ 4 := by
  have hτ4 : 0 < τ ^ 4 := by positivity
  have hpt : ∀ x, ((min (S x) 2 - 1) / τ ^ 2) ^ 2 ≤ 4 / τ ^ 4 * ψ (S x) := by
    intro x
    rw [div_pow, ← pow_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hτ4]
    exact (sq_truncation_le hψ1 hψ2 (hS x)).trans_eq (by ring)
  have hI : Integrable (fun x ↦ ((min (S x) 2 - 1) / τ ^ 2) ^ 2) μ :=
    (hψi.const_mul (4 / τ ^ 4)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨hI, (integral_mono hI (hψi.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, hJ]
  field_simp
  rfl

theorem measureReal_gt_two_le (hS : ∀ x, 0 < S x) (hSm : Measurable S)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (S x)) μ) :
    μ.real {x | 2 < S x} ≤ 4 * ∫ x, ψ (S x) ∂μ := by
  have hm : MeasurableSet {x | 2 < S x} := measurableSet_lt measurable_const hSm
  rw [← integral_indicator_one hm, ← integral_const_mul]
  refine integral_mono ((integrable_const 1).indicator hm) (hψi.const_mul 4) fun x ↦ ?_
  have h := indicator_gt_two_le hψ1 hψ2 (hS x)
  by_cases hx : x ∈ {x | 2 < S x}
  · rw [indicator_of_mem hx]
    rw [indicator_of_mem (show S x ∈ Ioi (2 : ℝ) from hx)] at h
    exact h
  · rw [indicator_of_notMem hx]
    have : (0 : ℝ) ≤ ψ (S x) := nonneg_of_divergence_bounds hψ1 hψ2 (hS x)
    linarith

theorem integral_cutoff_le (hS : ∀ x, 0 < S x) (hSm : Measurable S)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    (hψi : Integrable (fun x ↦ ψ (S x)) μ) (hτ : 0 < τ) (hJ : ∫ x, ψ (S x) ∂μ = τ ^ 4) {K : ℝ}
    (hK : 0 ≤ K) (hKτ : (K + 1) * τ ^ 2 ≤ 1 / 2) :
    (1 / 2 - 4 * ((K + 1) * τ ^ 2)) * ∫ x, ((min (S x) 2 - 1) / τ ^ 2) ^ 2 *
      max 0 (min 1 (K + 1 - |(min (S x) 2 - 1) / τ ^ 2|)) ∂μ ≤ 1 := by
  set g : ℝ → ℝ := fun u ↦ u ^ 2 * max 0 (min 1 (K + 1 - |u|)) with hg
  have hgb : ∀ u, |g u| ≤ (K + 1) ^ 2 := by
    intro u
    have h0 : 0 ≤ max 0 (min 1 (K + 1 - |u|)) := le_max_left _ _
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    rcases le_total (K + 1) |u| with h | h
    · have : max 0 (min 1 (K + 1 - |u|)) = 0 :=
        max_eq_left (le_trans (min_le_right _ _) (by linarith))
      simp only [this, mul_zero]
      positivity
    · have h1 : max 0 (min 1 (K + 1 - |u|)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have h2 : u ^ 2 ≤ (K + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      calc u ^ 2 * max 0 (min 1 (K + 1 - |u|)) ≤ u ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ (K + 1) ^ 2 := by linarith
  have hgc : Continuous g := by fun_prop
  have hI : Integrable (fun x ↦ g ((min (S x) 2 - 1) / τ ^ 2)) μ :=
    Integrable.of_bound (hgc.measurable.comp (by fun_prop)).aestronglyMeasurable ((K + 1) ^ 2)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hgb _)
  rw [← integral_const_mul]
  have hR : Integrable (fun x ↦ ψ (S x) / τ ^ 4) μ := hψi.div_const _
  refine (integral_mono (hI.const_mul _) hR fun x ↦
    mul_sq_cutoff_le hψ1 hψ2 hψ3 (hS x) hτ hK hKτ).trans ?_
  rw [integral_div, hJ, div_self (by positivity)]

end B0142
