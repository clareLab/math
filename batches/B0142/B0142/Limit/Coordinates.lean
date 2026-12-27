module

public import B0142.Limit.Level

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {M : α → Fin n → ℝ} {p : Fin n → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}

omit [MeasurableSpace α] [IsProbabilityMeasure μ] in
theorem sum_deviation_eq (hsum : ∑ i, p i = 1) {x : α} (hx : ∑ i, M x i ≤ 2)
    (hpos : ∀ i, 0 < M x i) (hτ : 0 < τ) :
    ∑ i, (min (M x i) 2 - p i) / τ = τ * ((min (∑ i, M x i) 2 - 1) / τ ^ 2) := by
  have hmin : ∀ i, min (M x i) 2 = M x i := fun i ↦ min_eq_left
    ((Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i)).trans hx)
  simp_rw [hmin, min_eq_left hx]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]
  field_simp

theorem integral_min_abs_sum_le (hpos : ∀ x i, 0 < M x i) (hMm : ∀ i, Measurable fun x ↦ M x i)
    (hsum : ∑ i, p i = 1) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ)
    (hτ : 0 < τ) (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4) :
    ∫ x, min |∑ i, (min (M x i) 2 - p i) / τ| 1 ∂μ ≤ 5 * τ + 4 * τ ^ 4 := by
  have hSm : Measurable fun x ↦ ∑ i, M x i := Finset.measurable_sum _ fun i _ ↦ hMm i
  have hS : ∀ x, 0 < ∑ i, M x i := fun x ↦ by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hsum
    · exact Finset.sum_pos (fun i _ ↦ hpos x i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨hU2i, hU2⟩ := integral_sq_deviation_le (μ := μ) hS hSm hψ1 hψ2 hψi hτ hJ
  set U : α → ℝ := fun x ↦ (min (∑ i, M x i) 2 - 1) / τ ^ 2 with hU
  have hψ0 : ∀ x, 0 ≤ ψ (∑ i, M x i) := fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hS x)
  have hpt : ∀ x, min |∑ i, (min (M x i) 2 - p i) / τ| 1 ≤
      τ * (1 + U x ^ 2) + 4 * ψ (∑ i, M x i) := by
    intro x
    rcases le_or_gt (∑ i, M x i) 2 with h | h
    · rw [sum_deviation_eq hsum h (hpos x) hτ]
      refine (min_le_left _ _).trans ?_
      rw [abs_mul, abs_of_pos hτ]
      have : |U x| ≤ 1 + U x ^ 2 := by nlinarith [sq_abs (U x), abs_nonneg (U x)]
      nlinarith [hψ0 x]
    · refine (min_le_right _ _).trans ?_
      have := hψ2 _ h.le
      nlinarith [sq_nonneg (U x)]
  have hRi : Integrable (fun x ↦ τ * (1 + U x ^ 2) + 4 * ψ (∑ i, M x i)) μ :=
    (((integrable_const 1).add hU2i).const_mul τ).add (hψi.const_mul 4)
  have hLi : Integrable (fun x ↦ min |∑ i, (min (M x i) 2 - p i) / τ| 1) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  refine (integral_mono hLi hRi hpt).trans ?_
  have i2 : Integrable (fun x ↦ 1 + U x ^ 2) μ := (integrable_const 1).add hU2i
  have i1 : Integrable (fun x ↦ τ * (1 + U x ^ 2)) μ := i2.const_mul τ
  have hU2' : ∫ x, U x ^ 2 ∂μ ≤ 4 := hU2
  rw [integral_add i1 (hψi.const_mul 4), integral_const_mul, integral_const_mul,
    integral_add (integrable_const 1) hU2i, hJ]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  nlinarith

theorem measureReal_close_linear_le (hpos : ∀ x i, 0 < M x i)
    (hMm : ∀ i, Measurable fun x ↦ M x i) (hsum : ∑ i, p i = 1)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) μ) (hτ : 0 < τ)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂μ = τ ^ 4) (c : ℝ) (w : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {x | ε ≤ |∑ i, (c + w i) * ((M x i - p i) / τ) -
        ∑ i, w i * ((min (M x i) 2 - p i) / τ)|} ≤ 4 * τ ^ 4 + 4 * (c * τ) ^ 2 / ε ^ 2 := by
  have hSm : Measurable fun x ↦ ∑ i, M x i := Finset.measurable_sum _ fun i _ ↦ hMm i
  have hS : ∀ x, 0 < ∑ i, M x i := fun x ↦ by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hsum
    · exact Finset.sum_pos (fun i _ ↦ hpos x i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨hU2i, hU2⟩ := integral_sq_deviation_le (μ := μ) hS hSm hψ1 hψ2 hψi hτ hJ
  set U : α → ℝ := fun x ↦ (min (∑ i, M x i) 2 - 1) / τ ^ 2 with hU
  have hsub : {x | ε ≤ |∑ i, (c + w i) * ((M x i - p i) / τ) -
      ∑ i, w i * ((min (M x i) 2 - p i) / τ)|} ⊆
      {x | 2 < ∑ i, M x i} ∪ {x | ε ^ 2 ≤ (c * τ) ^ 2 * U x ^ 2} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    by_contra h
    push Not at h
    have hmin : ∀ i, min (M x i) 2 = M x i := fun i ↦ min_eq_left
      ((Finset.single_le_sum (fun j _ ↦ (hpos x j).le) (Finset.mem_univ i)).trans h.1)
    have e : ∑ i, (c + w i) * ((M x i - p i) / τ) - ∑ i, w i * ((min (M x i) 2 - p i) / τ) =
        c * ∑ i, (min (M x i) 2 - p i) / τ := by
      simp_rw [hmin, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [e, sum_deviation_eq hsum h.1 (hpos x) hτ] at hx
    have h2 : ε ^ 2 ≤ (c * (τ * U x)) ^ 2 := by
      rw [← sq_abs (c * (τ * U x))]
      exact pow_le_pow_left₀ hε.le hx 2
    have : (c * (τ * U x)) ^ 2 = (c * τ) ^ 2 * U x ^ 2 := by ring
    linarith [h.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measureReal_gt_two_le (μ := μ) hS hSm hψ1 hψ2 hψi
  rw [hJ] at h1
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun x ↦ (c * τ) ^ 2 * U x ^ 2) (ae_of_all _ fun x ↦ by positivity)
    (hU2i.const_mul _) (ε ^ 2)
  rw [integral_const_mul] at h2
  have h3 : μ.real {x | ε ^ 2 ≤ (c * τ) ^ 2 * U x ^ 2} ≤ 4 * (c * τ) ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c * τ)]
  linarith

end B0142
