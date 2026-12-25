module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import SelbergDefinitions.Prescription.TwistPoly

@[expose] public section

noncomputable section
open Polynomial Filter Topology
open scoped ComplexConjugate

namespace Selberg.Prescription

def phase (d : ℕ) (q : ℝ × ℂ) : ℝ :=
  d * q.1 - 2 * (Complex.log (1 - q.2 * Complex.exp (q.1 * Complex.I))).im

def target (ε : ℂ) (j : ℕ) : ℝ := Complex.arg (-ε) + 2 * Real.pi * j

def rootAngle (d : ℕ) (ε z : ℂ) (j : ℕ) : ℝ :=
  Classical.epsilon fun φ : ℝ => phase d (φ, z) = target ε j

def rootPoint (d : ℕ) (ε z : ℂ) (j : ℕ) : ℂ := Complex.exp (rootAngle d ε z j * Complex.I)

def recRoot (d : ℕ) (ε z : ℂ) (j : ℕ) : ℂ := Complex.exp (-(rootAngle d ε z j : ℂ) * Complex.I)

end Selberg.Prescription
