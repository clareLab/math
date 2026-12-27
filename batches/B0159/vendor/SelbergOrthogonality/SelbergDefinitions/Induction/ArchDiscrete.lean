module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import SelbergDefinitions.Automorphic.Arch.Lie
public import SelbergDefinitions.Induction.Real

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ComplexConjugate FourierTransform
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Induction

namespace Selberg.Induction.ArchModel

def matDet (g : RealG 2) : ℝ := (g : RM 2).det

def sgnR (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

def alphaG (g : RealG 2) : ℂ :=
  ((((g : RM 2) 0 0 + (g : RM 2) 1 1) / 2 : ℝ) : ℂ) +
    ((((g : RM 2) 1 0 - (g : RM 2) 0 1) / 2 : ℝ) : ℂ) * Complex.I

def betaG (g : RealG 2) : ℂ :=
  ((((g : RM 2) 1 1 - (g : RM 2) 0 0) / 2 : ℝ) : ℂ) +
    ((((g : RM 2) 0 1 + (g : RM 2) 1 0) / 2 : ℝ) : ℂ) * Complex.I

def diskDenP (g : RealG 2) (w : ℂ) : ℂ :=
  starRingEnd ℂ (betaG g) * w + starRingEnd ℂ (alphaG g)

def diskMobP (g : RealG 2) (w : ℂ) : ℂ :=
  (alphaG g * w + betaG g) / diskDenP g w

def diskDenM (g : RealG 2) (w : ℂ) : ℂ :=
  betaG g * w + alphaG g

def diskMobM (g : RealG 2) (w : ℂ) : ℂ :=
  (starRingEnd ℂ (alphaG g) * w + starRingEnd ℂ (betaG g)) / diskDenM g w

def epsMat : RM 2 := Matrix.diagonal ![1, -1]

def epsGL : RealG 2 := by
  have epsMat_sq : epsMat * epsMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [epsMat, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨epsMat, epsMat, epsMat_sq, epsMat_sq⟩

end Selberg.Induction.ArchModel
