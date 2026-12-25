module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Order.IntermediateValue
public import SelbergDefinitions.FixedPoint.MasterOps
public import SelbergDefinitions.MainFinish.Signed
public import SelbergDefinitions.Statement.ShortPrimes

@[expose] public section

noncomputable section
open Finset Real
open Selberg.Interpolation

namespace Selberg.FixedPoint

def dataOf (d L : ℕ) (S : LocalData) (ε : ℕ → ℤˣ) : Data where
  d := d
  L := L
  e := twistE d PrimChar.one
  w := twistRoot d L PrimChar.one
  A := eulerCoeff (initFactor S ε)
  b := eulerCoeff (fun p => signed (ε p) (S.A0 p))

end Selberg.FixedPoint
