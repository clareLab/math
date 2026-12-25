module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.Interpolation

def phaseCoeff (A : ℕ → ℂ) (ψ : ℝ → ℝ) (d : ℕ) (M r v σ : ℝ) (n : ℕ) : ℂ :=
  A n * (ψ (r * n / M) : ℂ) * Complex.exp (Complex.I * ↑(σ * π * v * ((n:ℝ) / M) ^ (2 / (d:ℝ))))

end Selberg.Interpolation
