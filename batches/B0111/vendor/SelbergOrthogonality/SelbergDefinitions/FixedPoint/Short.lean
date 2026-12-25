module

public import SelbergDefinitions.FixedPoint.Composite

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.FixedPoint

def maj (C C0 θ : ℝ) (L n : ℕ) : ℝ := (n : ℝ) ^ (-θ) * mstar C C0 θ L n

end Selberg.FixedPoint
