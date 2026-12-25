module

public import SelbergDefinitions.Prescription.UnitCircle

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace Selberg

def twistPoly (d : ℕ) (ε z : ℂ) : ℂ[X] :=
  1 - C z * X + C ε * X ^ (d - 1) * (X - C (conj z))

end Selberg
