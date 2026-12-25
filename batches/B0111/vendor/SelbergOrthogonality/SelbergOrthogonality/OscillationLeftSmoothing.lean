module

public import SelbergOrthogonality.OscillationFactorSmoothing
public import SelbergOrthogonality.OscillationConvolutionMoment

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

def gaussianMomentKernel (m : ℕ) (v : ℝ) : ℝ := (1+|v|)^m * exp (-v^2)

end Selberg
