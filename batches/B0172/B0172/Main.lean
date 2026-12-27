module

public import B0172.Kernel.Formula
public import B0172.Kernel.NearIdentity
public import B0172.Propeller.Equality
public import B0172.Stability.NearOptimal
public import B0172.Statements.Main

@[expose] public section

namespace B0172

theorem three_label_formula : Statements.ThreeLabelFormula := by
  intro _ B hn hB _ _ _ _ _
  refine ⟨formula_conditions_of_bounds B, ?_⟩
  rintro ⟨h₁, h₂, h₃, r₁, r₂, r₃⟩
  exact three_label_formula_of_bounds hn hB h₁ h₂ h₃ r₁ r₂ r₃

theorem kernel_clustering_near_identity : Statements.ThreeLabelReduction :=
  threeLabelReduction_of propeller_equality three_label_formula

theorem propeller_stability : Statements.PropellerStability :=
  propellerStability_of propeller_equality

end B0172
