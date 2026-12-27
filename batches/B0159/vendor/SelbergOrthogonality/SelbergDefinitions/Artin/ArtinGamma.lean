module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import SelbergDefinitions.Artin.Conductor
public import SelbergDefinitions.Reflection.CharsP
public import SelbergDefinitions.Reflection.Strip
public import SelbergDefinitions.Statement.Langlands

@[expose] public section

noncomputable section
open Complex Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Artin
open Reflection

def Nf (q : ℕ) : ℝ := 3 ^ (1 + aexp q) * (qc q : ℝ) ^ 2

def Jf (q : ℕ) (s : ℂ) : ℂ := ((Nf q : ℝ) : ℂ) ^ (s / 2) * Gammaℂ s

end Selberg.Artin
