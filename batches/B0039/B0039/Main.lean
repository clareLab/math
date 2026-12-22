module

public import B0039.Proper
public import B0039.Comparison.Main

@[expose] public section

namespace B0039
open Statements

theorem sofic_gaussian_action : SoficGaussianAction := by
  intro hH
  obtain ⟨C, hCpos, hC⟩ := exists_entropyEnergyComparison hH
  exact soficGaussianAction_of_entropyEnergyComparison hCpos hC

theorem sofic_proper_action : SoficProperAction := by
  intro hH Γ _ _ hΓ
  obtain ⟨C, hCpos, hC⟩ := exists_entropyEnergyComparison hH
  obtain ⟨X, hX, ρ, o, hρ⟩ := soficProperAction_of_entropyEnergyComparison hCpos hC Γ hΓ
  exact ⟨X, ⟨o⟩, hX, ρ, hρ⟩

theorem residually_finite_proper_action : ResiduallyFiniteProperAction :=
  fun hH Γ _ _ _ => sofic_proper_action hH Γ (isSofic_of_residuallyFinite Γ)

theorem finite_or_not_sofic : FiniteOrNotSofic := by
  intro hH Γ _ _ hFP
  obtain ⟨C, hCpos, hC⟩ := exists_entropyEnergyComparison hH
  exact finite_or_not_sofic_of_entropyEnergyComparison hCpos hC Γ hFP

theorem hadamard_expanders_of_sofic_fixed_point : HadamardExpandersOfSoficFixedPoint := by
  intro Γ _ _ _ hΓ hFP hH
  rcases finite_or_not_sofic hH Γ hFP with h | h
  · exact not_finite Γ
  · exact h hΓ

theorem sofic_proper_actions : SoficProperActions :=
  ⟨sofic_proper_action, residually_finite_proper_action⟩

theorem sofic_fixed_points : SoficFixedPoints :=
  ⟨hadamard_expanders_of_sofic_fixed_point, finite_or_not_sofic⟩

end B0039
