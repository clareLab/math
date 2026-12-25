module

public import B0070.OrnsteinUhlenbeck.HalfSpace
public import B0124.Normal.Orthant

@[expose] public section

namespace B0124

open B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem noiseStability_halfSpace_eq_upperOrthantProbability {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ (halfSpace u b) = upperOrthantProbability ρ b b := by
  set s := √(1 - ρ ^ 2)
  set ψ : ℝ → ℝ := fun t ↦ (Ici b).indicator 1 t * normalCdf ((ρ * t - b) / s)
  have hψ : StronglyMeasurable ψ :=
    ((stronglyMeasurable_const.indicator measurableSet_Ici).mul
      (continuous_normalCdf.comp (by fun_prop)).stronglyMeasurable)
  have h1 : noiseStability ρ (halfSpace u b) =
      ∫ x, ψ ⟪u, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    unfold noiseStability
    congr 1
    ext x
    rw [ornsteinUhlenbeck_indicator_halfSpace hu b hρ x]
    simp only [ψ]
    by_cases hx : b ≤ ⟪u, x⟫
    · rw [indicator_of_mem (show x ∈ halfSpace u b from hx),
        indicator_of_mem (show ⟪u, x⟫ ∈ Ici b from hx)]
      rfl
    · rw [indicator_of_notMem (show x ∉ halfSpace u b from hx),
        indicator_of_notMem (show ⟪u, x⟫ ∉ Ici b from hx)]
  rw [h1, integral_comp_inner u hψ, hu, integral_gaussianReal_eq]
  simp only [one_mul, smul_eq_mul, ψ]
  have h2 : (fun t ↦ phi t * ((Ici b).indicator 1 t * normalCdf ((ρ * t - b) / s))) =
      (Ici b).indicator (fun t ↦ phi t * (1 - normalCdf ((b - ρ * t) / s))) := by
    ext t
    by_cases ht : t ∈ Ici b
    · rw [indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, one_mul, ← normalCdf_neg]
      congr 2
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, mul_zero]
  rw [h2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  rfl

theorem noiseStability_halfSpace_of_mem_Ioo {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ (halfSpace u b) =
      halfSpaceNoiseStability ρ
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (halfSpace u b)) := by
  rw [noiseStability_halfSpace_eq_upperOrthantProbability hu b hρ, stdGaussian_real_halfSpace hu,
    upperOrthantProbability_self hρ]

end B0124
