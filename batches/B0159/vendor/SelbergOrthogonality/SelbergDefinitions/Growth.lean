module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology

namespace Selberg

def QuadraticGrowth (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ exp (C * (1 + ‖z‖)^2)

end Selberg
