module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Reflection

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate

namespace Selberg

def cmult (c : ℕ → ℂ) : Coeff :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => c p ^ k, by simp⟩

end Selberg
