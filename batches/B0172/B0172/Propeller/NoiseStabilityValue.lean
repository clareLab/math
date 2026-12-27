module

public import B0172.Propeller.Reflection
public import B0172.Gaussian.SmallBall

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation "γ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem preimage_propellerCell_plane (j : Fin 3) :
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![u, v] i))) ⁻¹' propellerCell e₀ e₁ j =
      propellerCell u v j := by
  ext x
  simp only [mem_preimage, mem_propellerCell]
  have key : ∀ l : ℕ, ⟪propellerPoint e₀ e₁ l,
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![u, v] i))) x⟫ =
      ⟪propellerPoint u v l, x⟫ := by
    intro l
    simp only [propellerPoint, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rfl
  simp only [key]

theorem integral_indicator_mul_ornsteinUhlenbeck_propellerCell (j : Fin 3) (ρ : ℝ) :
    ∫ x, (propellerCell u v j).indicator 1 x *
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x ∂γ =
      ∫ y, (propellerCell e₀ e₁ j).indicator 1 y *
        ornsteinUhlenbeck ρ ((propellerCell e₀ e₁ j).indicator 1) y ∂γ₂ := by
  set Q := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![u, v] i))
  have hmap := map_stdGaussian_orthonormal_two hu hv huv
  have hpre := preimage_propellerCell_plane (u := u) (v := v) j
  set C := propellerCell e₀ e₁ j
  have hC : MeasurableSet C := measurableSet_propellerCell _ _ _
  have hind : ∀ x, (propellerCell u v j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x =
      C.indicator 1 (Q x) := by
    intro x
    rw [← hpre]
    by_cases hx : Q x ∈ C
    · rw [indicator_of_mem (show x ∈ Q ⁻¹' C from hx), indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (show x ∉ Q ⁻¹' C from hx), indicator_of_notMem hx]
  have hT : ∀ x, ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x =
      ornsteinUhlenbeck ρ (C.indicator 1) (Q x) := by
    intro x
    unfold ornsteinUhlenbeck
    simp_rw [hind, map_add, map_smul]
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
        C.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (ρ • Q x + √(1 - ρ ^ 2) • z) :=
      (measurable_one.indicator hC).comp (by fun_prop)
    rw [← hmap, integral_map Q.continuous.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hind, hT]
  have hm2 : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
      C.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y * ornsteinUhlenbeck ρ (C.indicator 1) y :=
    (measurable_one.indicator hC).mul (measurable_ornsteinUhlenbeck
      (measurable_one.indicator hC) ρ)
  rw [← hmap, integral_map Q.continuous.aemeasurable hm2.aestronglyMeasurable]

theorem noiseStabilitySlope_propeller (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : ρ ≠ 0) :
    noiseStabilitySlope ρ (propeller u v σ) = ρ⁻¹ * ∑ j : Fin 3,
      (∫ y, (propellerCell e₀ e₁ j).indicator 1 y *
        ornsteinUhlenbeck ρ ((propellerCell e₀ e₁ j).indicator 1) y ∂γ₂ - (1 / 3) ^ 2) := by
  rw [noiseStabilitySlope, ite_eq_right hρ]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map σ)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : propeller u v σ (σ j) = propellerCell u v j := propeller_apply_self u v σ j
    rw [e, integral_indicator_mul_ornsteinUhlenbeck_propellerCell hu hv huv,
      measureReal_propellerCell hu hv huv]
  · intro m _ hm
    have hm' : ∀ j, σ j ≠ m := fun j hj ↦ hm (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    rw [propeller_apply_of_notMem u v σ hm']
    simp [ornsteinUhlenbeck]

end Orthonormal

theorem noiseStabilitySlope_propeller_eq {u v u' v' : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) (huv' : ⟪u', v'⟫ = 0)
    (σ σ' : Fin 3 ↪ Fin k) (ρ : ℝ) :
    noiseStabilitySlope ρ (propeller u v σ) = noiseStabilitySlope ρ (propeller u' v' σ') := by
  by_cases hρ : ρ = 0
  · rw [noiseStabilitySlope, noiseStabilitySlope, ite_eq_left hρ, ite_eq_left hρ,
      (propeller_partition_value hu hv huv σ).2, (propeller_partition_value hu' hv' huv' σ').2]
  · rw [noiseStabilitySlope_propeller hu hv huv σ hρ,
      noiseStabilitySlope_propeller hu' hv' huv' σ' hρ]

end B0172
