module

public import B0142.Posterior.Vector
public import B0142.Recovery.Hilbert

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem recovery_total_variation : Statements.RecoveryTotalVariation := by
  intro d H _ _ _ _ _ Ω _ P _ X G V hX hG hV hV1 hGlaw hind
  have hT : Measurable (fun ω ↦ (X ω, V ω)) := hX.prodMk hV.measurable
  have h1 := integral_norm_sq_condExp_le (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG
    measurable_fst hGlaw hind (v := Prod.snd) measurable_snd hV hV1
  have h2 := totalVariation_map_add_eq (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG
    measurable_fst hGlaw hind
  simp only at h1 h2
  have hXG : X + G = fun ω ↦ X ω + G ω := Pi.add_def X G
  unfold varianceCondExp
  rw [hXG, h2]
  have e : ∀ D : ℝ, 2 ^ 42 * π * (D / 2) =
      2 ^ 42 / (∫ t, |t| ∂gaussianReal 0 1) ^ 2 * D := fun D ↦ by
    rw [sq_integral_abs_gaussianReal, div_div_eq_mul_div]
    ring
  rw [e]
  exact h1

end B0142
