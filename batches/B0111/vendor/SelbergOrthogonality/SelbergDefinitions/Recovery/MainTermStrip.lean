module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import SelbergDefinitions.Line
public import SelbergDefinitions.TwistGammaFactor

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def zStar (s : ℂ) : ℂ := (s + 2) * (3 - s)

def cosBase (s : ℂ) : ℂ := 2 * Complex.cos (π * (s - 1 / 2) / 2)

def signB (ς : ℝ) (s : ℂ) : ℂ := if ς = 1 then 1 else Complex.tan (s - 1 / 2)

def mainNu (h τ : ℝ) : ℝ := 1 / 2 + h * τ

def mainH (h κ τ : ℝ) (W B : ℂ → ℂ) (s : ℂ) : ℂ :=
  zStar s ^ (((h + κ - mainNu h τ) / 2 : ℝ) : ℂ) / cosBase s ^ (h : ℂ) * W s * B s

def mainM (G : ℂ → ℂ) (h κ τ : ℝ) (W B : ℂ → ℂ) (s : ℂ) : ℂ := mainH h κ τ W B s / G s

def mainWc (G : ℂ → ℂ) (h κ τ : ℝ) (W B : ℂ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * π)) * ∫ t : ℝ, mainM G h κ τ W B (line (7 / 5) t) * (x : ℂ) ^ (line (7 / 5) t - 1)

def mainW (G : ℂ → ℂ) (h κ τ ς : ℝ) (x : ℝ) : ℝ := (mainWc G h κ τ (fun _ => 1) (signB ς) x).re

def mainBeta (h κ ς : ℝ) : ℝ := π * (κ + h / 2) / 2 + π / 4 - π * (1 - ς) / 4

end Selberg
