module

public import B0049.Comparison.Basic
public import B0049.Gaussian.Linear

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem integrable_inner_pow (e : H) (k : ℕ) :
    Integrable (fun x ↦ ⟪e, x⟫ ^ k) (stdGaussian H) := by
  have h : Integrable (fun t : ℝ ↦ (‖e‖ * t) ^ k) (gaussianReal 0 1) := by
    have hk : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      have hm : MemLp (id : ℝ → ℝ) (k : ENNReal) (gaussianReal 0 1) :=
        IsGaussian.memLp_id _ _ (by simp)
      refine (hm.integrable_norm_pow hkpos.ne').mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
      simp [norm_pow]
    exact (hk.const_mul (‖e‖ ^ k)).congr (ae_of_all _ fun t ↦ by simp [mul_pow])
  exact (integrable_comp_inner_iff e (ψ := fun t ↦ t ^ k)
    (continuous_pow k).stronglyMeasurable).2 h

theorem section_moments {F : Set H} (hFc : IsClosed F) {e : H} (he : ‖e‖ = 1) (k : ℕ) :
    ∫ y in F, ⟪e, y⟫ ^ k ∂stdGaussian H = ∫ t, t ^ k * (phi t * sectionMass F e t) := by
  rw [setIntegral_comp_inner_eq hFc he (ψ := fun t ↦ t ^ k)
    (integrable_inner_pow e k)]
  congr 1
  ext t
  ring

theorem section_mass {F : Set H} (hFc : IsClosed F) {e : H} (he : ‖e‖ = 1) :
    (stdGaussian H F).toReal = ∫ t, phi t * sectionMass F e t := by
  have h := section_moments hFc he 0
  simp only [pow_zero, one_mul, integral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul, mul_one, measureReal_def] at h
  exact h

end B0049
