module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import SelbergDefinitions.Line
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate

namespace Selberg

def value (m : ℕ) (g : ℂ → ℂ) (s : ℂ) := g s / (s-1)^m

namespace Archimedean
variable (A : Archimedean)

def reciprocal (s : ℂ) :=
  (A.Q:ℂ)^(-s) * ∏ j, (Complex.Gamma (A.weight j * s + A.shift j))⁻¹

end Archimedean
end Selberg
