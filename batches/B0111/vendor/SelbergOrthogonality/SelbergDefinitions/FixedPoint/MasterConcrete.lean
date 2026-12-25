module

public import SelbergDefinitions.FixedPoint.MasterOps
public import SelbergDefinitions.TwistContinuation

@[expose] public section

noncomputable section
open Finset Real MeasureTheory Set Filter
open scoped Classical Topology ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

def rootSign (d L : ℕ) : ℝ := (twistRoot d L PrimChar.one).re

end Selberg.FixedPoint
