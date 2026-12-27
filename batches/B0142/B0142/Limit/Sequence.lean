module

public import B0142.Limit.Logarithm
public import B0142.Limit.Transfer
public import B0142.Limit.Weak
public import B0142.Quantile.Slutsky
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Topology.Sequences

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem integral_tail_coordinate_le {d n : ℕ} (hn : 2 ≤ n)
    {M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {p : Fin n → ℝ} {ψ : ℝ → ℝ} {τ : ℝ} (hpos : ∀ x i, 0 < M x i)
    (hcont : ∀ i, Continuous fun x ↦ M x i)
    (hlog : ∀ A : Finset (Fin n), A.Nonempty → ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M x i))
    (hint : ∀ i, Integrable (fun x ↦ M x i) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hp : ∀ i, ∫ x, M x i ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = p i) (hsum : ∑ i, p i = 1)
    (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hτ : 0 < τ) (hτ8 : τ ^ 2 ≤ 1 / 8)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = τ ^ 4) (i : Fin n)
    (R : ℝ) :
    ∫ x, max (((min (M x i) 2 - p i) / τ) ^ 2 - R) 0 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1 + 64 * τ ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set N : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j ∈ Finset.univ.erase i, M x j with hN
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hMN : ∀ x, M x i + N x = ∑ j, M x j := fun x ↦
    Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have hNpos : ∀ x, 0 < N x := fun x ↦ Finset.sum_pos (fun j _ ↦ hpos x j) hne
  have hNc : Continuous N := continuous_finsetSum _ fun j _ ↦ hcont j
  have hNi : Integrable N γ := integrable_finsetSum _ fun j _ ↦ hint j
  have hS : ∫ x, (M x i + N x) ∂γ = 1 := by
    simp_rw [hMN]
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    simp_rw [hp]
    exact hsum
  have hSpos : ∀ x, 0 < ∑ j, M x j := fun x ↦ by rw [← hMN]; exact add_pos (hpos x i) (hNpos x)
  have hSm : Measurable fun x ↦ ∑ j, M x j :=
    (continuous_finsetSum _ fun j _ ↦ hcont j).measurable
  obtain ⟨-, hD⟩ := integral_abs_sub_one_le (μ := γ) hSpos hSm hψ1 hψ2 hψm hψi
  rw [hJ] at hD
  have hτ4 : √(τ ^ 4) = τ ^ 2 := by
    rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [hτ4] at hD
  have hD' : ∫ x, |M x i + N x - 1| ∂γ ≤ 3 * τ ^ 2 := by
    simp_rw [hMN]
    nlinarith [sq_nonneg τ]
  have hτ1 : τ ≤ 1 := by nlinarith
  have h := integral_tail_truncation_le (hpos · i) hNpos (hcont i) hNc
    (by simpa using hlog {i} (Finset.singleton_nonempty i)) (hlog _ hne) (hint i) hNi hS hψ1 hψ2
    (by simp_rw [hMN]; exact hψi) hτ hτ1 (by simp_rw [hMN]; exact hJ.le) hD' R
  rwa [hp] at h

variable {d n : ℕ} {M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {p : Fin n → ℝ} {ψ : ℝ → ℝ}
  {τ : ℝ}

theorem continuous_deviation (hcont : ∀ i, Continuous fun x ↦ M x i) :
    Continuous fun x ↦ ((min (∑ i, M x i) 2 - 1) / τ ^ 2,
      fun i ↦ (min (M x i) 2 - p i) / τ) := by
  refine Continuous.prodMk ?_ (continuous_pi fun i ↦ ?_)
  · exact (((continuous_finsetSum _ fun i _ ↦ hcont i).min continuous_const).sub
      continuous_const).div_const _
  · exact (((hcont i).min continuous_const).sub continuous_const).div_const _

theorem deviation_bounds (hn : 2 ≤ n) (hpos : ∀ x i, 0 < M x i)
    (hcont : ∀ i, Continuous fun x ↦ M x i)
    (hlog : ∀ A : Finset (Fin n), A.Nonempty → ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M x i))
    (hint : ∀ i, Integrable (fun x ↦ M x i) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hp : ∀ i, ∫ x, M x i ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = p i) (hsum : ∑ i, p i = 1)
    (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (∑ i, M x i)) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hτ : 0 < τ) (hτ8 : τ ^ 2 ≤ 1 / 8)
    (hJ : ∫ x, ψ (∑ i, M x i) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = τ ^ 4) :
    (Integrable (fun x ↦ ((min (∑ i, M x i) 2 - 1) / τ ^ 2) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x, ((min (∑ i, M x i) 2 - 1) / τ ^ 2) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 4) ∧
    (∀ x i, |(min (M x i) 2 - p i) / τ| ≤ 2 / τ) ∧
    (∀ i, Integrable (fun x ↦ ((min (M x i) 2 - p i) / τ) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ i, ∫ x, ((min (M x i) 2 - p i) / τ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2) 0 ∂gaussianReal 0 1 + 8) := by
  have hSpos : ∀ x, 0 < ∑ i, M x i := fun x ↦
    Finset.sum_pos (fun i _ ↦ hpos x i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSm : Measurable fun x ↦ ∑ i, M x i :=
    (continuous_finsetSum _ fun i _ ↦ hcont i).measurable
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by
    rw [← hp i]
    exact integral_nonneg fun x ↦ (hpos x i).le
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
  have hZb : ∀ x i, |(min (M x i) 2 - p i) / τ| ≤ 2 / τ := fun x i ↦ by
    rw [abs_div, abs_of_pos hτ]
    exact div_le_div_of_nonneg_right (abs_min_sub_le_two (hpos x i) (hp0 i) (hp1 i)) hτ.le
  have hZ2 : ∀ i, Integrable (fun x ↦ ((min (M x i) 2 - p i) / τ) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦
    Integrable.of_bound (by fun_prop) ((2 / τ) ^ 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZb x i) 2)
  refine ⟨integral_sq_deviation_le hSpos hSm hψ1 hψ2 hψi hτ hJ, hZb, hZ2, fun i ↦ ?_⟩
  have h := integral_tail_coordinate_le hn hpos hcont hlog hint hp hsum hψm hψ1 hψ2 hψi hτ hτ8
    hJ i 0
  have e : ∀ x, max (((min (M x i) 2 - p i) / τ) ^ 2 - 0) 0 = ((min (M x i) 2 - p i) / τ) ^ 2 :=
    fun x ↦ by rw [sub_zero, max_eq_left (sq_nonneg _)]
  simp_rw [e, sub_zero] at h
  linarith

end B0142
