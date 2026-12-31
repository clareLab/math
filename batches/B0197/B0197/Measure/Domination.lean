module

public import B0197.Measure.Representation

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Set
open scoped NNReal CompactlySupported ZeroAtInfty

noncomputable section

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace X] [BorelSpace X]

theorem exists_density_of_le [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    [FiniteDimensional ℝ E] [CompleteSpace E] (m : Measure X) [IsFiniteMeasure m] [m.Regular]
    (Λ : StrongDual ℝ C₀(X, E)) (hΛ : ∀ G : C₀(X, E), |Λ G| ≤ ∫ x, ‖G x‖ ∂m) :
    ∃ ρ : X → E, StronglyMeasurable ρ ∧ (∀ x, ‖ρ x‖ ≤ 1) ∧
      ∀ G : C₀(X, E), Λ G = ∫ x, inner ℝ (ρ x) (G x) ∂m := by
  have hu : ∀ G : C_c(X, E), |compactFunctional Λ G| ≤
      m.real univ ^ (1 / (2 : ℝ)) * ‖compactToLp m G‖ := fun G =>
    (hΛ (zeroAtInftyOfCompact G)).trans (integral_norm_le_mul_norm_toLp m (memLp_compact m G))
  obtain ⟨g, -, hg⟩ := exists_extension_of_le (compactToLp m) (compactFunctional Λ)
    (Real.rpow_nonneg measureReal_nonneg _) hu
  set ρ := (InnerProductSpace.toDual ℝ (Lp E 2 m)).symm g
  have hρ : ∀ G : C_c(X, E), Λ (zeroAtInftyOfCompact G) = ∫ x, inner ℝ (ρ x) (G x) ∂m := by
    intro G
    have h1 : Λ (zeroAtInftyOfCompact G) = g (compactToLp m G) := (hg G).symm
    rw [h1, ← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_compact m G).coeFn_toLp] with x hx
    rw [compactToLp_apply, hx]
  have hae := ae_norm_le_one_of_abs_integral_le m ρ fun G => by
    rw [← hρ G]
    exact hΛ _
  have hρs : StronglyMeasurable fun x => ρ x := Lp.stronglyMeasurable ρ
  set B := {x | ‖ρ x‖ ≤ 1}
  have hB : MeasurableSet B := measurableSet_le hρs.norm.measurable measurable_const
  set σ : X → E := B.indicator fun x => ρ x
  have hσs : StronglyMeasurable σ := hρs.indicator hB
  have hσ1 : ∀ x, ‖σ x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ B
    · simp only [σ, indicator_of_mem hx]
      exact hx
    · simp only [σ, indicator_of_notMem hx, norm_zero, zero_le_one]
  have hσρ : σ =ᵐ[m] fun x => ρ x := by
    filter_upwards [hae] with x hx
    exact indicator_of_mem hx _
  refine ⟨σ, hσs, hσ1, eq_integral_of_compact Λ m hσs hσ1 fun H => ?_⟩
  rw [hρ H]
  refine integral_congr_ae ?_
  filter_upwards [hσρ] with x hx
  rw [hx]

theorem exists_density_of_le_mul [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    [FiniteDimensional ℝ E] [CompleteSpace E] (m : Measure X) [IsFiniteMeasure m] [m.Regular]
    (Λ : StrongDual ℝ C₀(X, E)) {c : ℝ} (hc : 0 < c)
    (hΛ : ∀ G : C₀(X, E), |Λ G| ≤ c * ∫ x, ‖G x‖ ∂m) :
    ∃ ρ : X → E, StronglyMeasurable ρ ∧ (∀ x, ‖ρ x‖ ≤ c) ∧
      ∀ G : C₀(X, E), Λ G = ∫ x, inner ℝ (ρ x) (G x) ∂m := by
  obtain ⟨ρ, hρs, hρ1, hρ⟩ := exists_density_of_le m (c⁻¹ • Λ) fun G => by
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]
    calc c⁻¹ * |Λ G| ≤ c⁻¹ * (c * ∫ x, ‖G x‖ ∂m) :=
          mul_le_mul_of_nonneg_left (hΛ G) (inv_pos.2 hc).le
      _ = ∫ x, ‖G x‖ ∂m := by field_simp
  refine ⟨fun x => c • ρ x, hρs.const_smul c, fun x => ?_, fun G => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (hρ1 x)
  · have h := hρ G
    rw [smul_apply, smul_eq_mul] at h
    simp only [real_inner_smul_left]
    rw [integral_const_mul, ← h]
    field_simp

end

end B0197
