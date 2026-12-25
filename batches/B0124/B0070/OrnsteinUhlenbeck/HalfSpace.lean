module

public import B0070.OrnsteinUhlenbeck.Semigroup

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem measurableSet_halfSpace (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    MeasurableSet (halfSpace u b) :=
  measurableSet_le measurable_const (by fun_prop)

theorem stdGaussian_real_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) :
    (γ[n]).real (halfSpace u b) = 1 - normalCdf b :=
  stdGaussian_real_inner_Ici hu b

theorem ornsteinUhlenbeck_indicator_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s ((halfSpace u b).indicator 1) x =
      normalCdf ((s * ⟪u, x⟫ - b) / √(1 - s ^ 2)) := by
  have hc : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
  set c := √(1 - s ^ 2)
  have hset : (fun y ↦ (halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
      (s • x + c • y)) = {y | (b - s * ⟪u, x⟫) / c ≤ ⟪u, y⟫}.indicator 1 := by
    ext y
    simp only [indicator, halfSpace, Set.mem_ofPred_eq, inner_add_right, inner_smul_right,
      Pi.one_apply]
    have : b ≤ s * ⟪u, x⟫ + c * ⟪u, y⟫ ↔ (b - s * ⟪u, x⟫) / c ≤ ⟪u, y⟫ := by
      rw [div_le_iff₀ hc]
      constructor <;> intro h <;> linarith
    simp only [this]
  unfold ornsteinUhlenbeck
  rw [hset, integral_indicator_one (measurableSet_le measurable_const (by fun_prop)),
    stdGaussian_real_inner_Ici hu, ← normalCdf_neg]
  congr 1
  ring

theorem noiseStability_eq_integral_sq {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    noiseStability (s ^ 2) A =
      ∫ x, ornsteinUhlenbeck s (A.indicator 1) x ^ 2 ∂γ[n] := by
  rw [noiseStability, sq,
    integral_mul_ornsteinUhlenbeck_eq_integral_sq (linearGrowth_indicator hA) hs]

theorem noiseStability_zero (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    noiseStability 0 A = (γ[n]).real A ^ 2 := by
  unfold noiseStability
  simp_rw [ornsteinUhlenbeck_zero, integral_indicator_one hA]
  rw [integral_mul_const, integral_indicator_one hA, sq]

end B0070
