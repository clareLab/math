module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Prod
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Tactic.Group
public import SelbergDefinitions.Automorphic.RS.Coset

@[expose] public section

noncomputable section
open Finset Matrix Filter Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp
open Selberg

variable {n : ℕ}

def iota (v : Place) : GL (Fin n) ℚ_[pr v] →* GL (Fin n) FiniteAdeles := (liftGL v).comp (ofP v)

end Selberg.Automorphic.Cusp
