module

public import SelbergDefinitions.Reflection.Strip
public import SelbergDefinitions.TwistPrimitive.Completed

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

def Gf (D u : ℝ) {n : ℕ} (β : Fin n → ℝ) (Q : ℝ) (s : ℂ) : ℂ :=
  ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s * Complex.Gamma (D * s + u) * ∏ j, (s + β j)

end Selberg.Reflection
