module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import SelbergDefinitions.Automorphic.Local.Char
public import SelbergDefinitions.Induction.Finite
public import SelbergDefinitions.Statement.Representation

@[expose] public section

noncomputable section
open Finset Matrix
open scoped ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.Measure

namespace Selberg.Induction
variable {n : ℕ}

abbrev RealG (n : ℕ) := GL (Fin n) ℝ

abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def tri (g : RealG n) : RealG n := Classical.epsilon (fun b => b ∈ Bsub n ∧ ∃ k ∈ Ksub n, g = b * k)

end Selberg.Induction
