module

public import B0049.Median.IntrinsicVolume
public import B0049.Cone.General
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem hasDerivAt_firstIntrinsicVolume_perturbPoint {k : ℕ} [NeZero k] {x : Fin k → E} {p : E}
    (hp : ∃ i, x i = p) (u : E) :
    HasDerivAt (fun s ↦ firstIntrinsicVolume (perturbPoint x p u s))
      ⟪u, scaledFirstMoment (normalCone x p)⟫ 0 := by
  have hK := (isClosed_normalCone x p).measurableSet
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hind : Measurable ((normalCone x p).indicator fun g ↦ ⟪u, g⟫) :=
    (continuous_const.inner continuous_id).measurable.indicator hK
  have hlip : ∀ g : E, LipschitzOnWith (Real.nnabs |⟪u, g⟫|)
      (fun s ↦ supportFun (perturbPoint x p u s) g) univ := by
    intro g
    refine LipschitzOnWith.of_dist_le_mul fun s _ s' _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_abs]
    exact (abs_supportFun_perturbPoint_sub x p u s s' g).trans (le_of_eq (mul_comm _ _))
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := stdGaussian E)
    (F := fun s g ↦ supportFun (perturbPoint x p u s) g)
    (F' := (normalCone x p).indicator fun g ↦ ⟪u, g⟫) (x₀ := 0)
    (bound := fun g ↦ |⟪u, g⟫|) univ_mem
    (Eventually.of_forall fun s ↦ (continuous_supportFun _).aestronglyMeasurable)
    (integrable_supportFun _) hind.aestronglyMeasurable (ae_of_all _ hlip)
    (hid.const_inner u).abs
    (by
      filter_upwards [ae_inner_ne_of_ne x] with g hg
      simpa using hasDerivAt_comp_supportFun_perturbPoint (G := fun y ↦ y) (G' := fun _ ↦ 1)
        (fun y ↦ hasDerivAt_id' y) hp u g hg)
  have e : ∫ g, (normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g ∂stdGaussian E =
      ⟪u, ∫ g in normalCone x p, g ∂stdGaussian E⟫ := by
    rw [integral_indicator hK, integral_inner hid.integrableOn]
  simp only [firstIntrinsicVolume_def]
  rw [scaledFirstMoment, gaussianFirstMoment, real_inner_smul_right, ← e]
  exact hd.2.const_mul _

end B0049
