module

public import Mathlib.Algebra.Order.Field.GeomSum
public import SelbergDefinitions.FixedPoint.Short
public import SelbergDefinitions.Interpolation.Operators

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

def lvP (L a : ℕ) : ℝ := 2 ^ a * (L : ℝ)

def retFin (L a : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8) ×ˢ (range (mainLevels.count (lvP L a) 7))).filter
    (fun ij => mainLevels.Retained (lvP L a) ij.1 ij.2)

end Selberg.FixedPoint
