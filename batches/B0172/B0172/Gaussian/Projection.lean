module

public import B0070.Gaussian.Projection
public import B0172.Normal.Basic

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

export B0070 (map_inner_stdGaussian integral_comp_inner stdGaussian_inner_preimage
  stdGaussian_inner_eq stdGaussian_real_inner_Ici stdGaussian_map_neg integrable_inner_stdGaussian
  integral_inner_stdGaussian memLp_inner_stdGaussian integral_inner_mul_inner_stdGaussian
  setIntegral_inner_Ici_inner setIntegral_inner_Ici_id)

theorem integrable_comp_inner_iff (v : E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} (hψ : StronglyMeasurable ψ) :
    Integrable (fun x ↦ ψ ⟪v, x⟫) (stdGaussian E) ↔
      Integrable (fun t ↦ ψ (‖v‖ * t)) (gaussianReal 0 1) := by
  have h1 := integrable_map_measure (μ := stdGaussian E) (f := fun x ↦ ⟪v, x⟫)
    hψ.aestronglyMeasurable (by fun_prop)
  have h2 := integrable_map_measure (μ := gaussianReal 0 1) (f := fun t ↦ ‖v‖ * t)
    hψ.aestronglyMeasurable (by fun_prop)
  rw [map_inner_stdGaussian] at h1
  exact h1.symm.trans h2

theorem integrable_inner_smul_stdGaussian (v : E) :
    Integrable (fun x ↦ ⟪v, x⟫ • x) (stdGaussian E) := by
  have h1 := memLp_inner_stdGaussian v 2 (by simp)
  have h2 := (IsGaussian.memLp_id (stdGaussian E) 2 (by simp)).norm
  have h3 : Integrable ((fun x ↦ ⟪v, x⟫) * fun x ↦ ‖id x‖) (stdGaussian E) :=
    h1.integrable_mul h2
  refine h3.norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp [norm_smul]

theorem integral_inner_smul_stdGaussian (v : E) :
    ∫ x, ⟪v, x⟫ • x ∂stdGaussian E = v := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [← integral_inner (integrable_inner_smul_stdGaussian v)]
  simp_rw [inner_smul_right]
  rw [show (fun x ↦ ⟪v, x⟫ * ⟪w, x⟫) = fun x ↦ ⟪w, x⟫ * ⟪v, x⟫ from funext fun x ↦ mul_comm _ _,
    integral_inner_mul_inner_stdGaussian]

end B0172
