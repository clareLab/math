module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Selberg.Automorphic.Arch
variable {n : ℕ}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def unitSet (n : ℕ) : Set (Mat n) := {M | IsUnit (Matrix.of M)}

open scoped Classical in
def ext (V : GL (Fin n) ℝ → ℂ) : Mat n → ℂ :=
  fun M => if h : IsUnit (Matrix.of M) then V h.unit else 0

def Smooth (V : GL (Fin n) ℝ → ℂ) : Prop := ContDiffOn ℝ ∞ (ext V) (unitSet n)

def R (X : Matrix (Fin n) (Fin n) ℝ) (V : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  fun g => deriv (fun t : ℝ => V (g * expGL (t • X))) 0

end Selberg.Automorphic.Arch
