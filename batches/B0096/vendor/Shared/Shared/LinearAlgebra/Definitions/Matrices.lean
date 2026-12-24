-- Changed for B0080: converted to a Lean module (see PROVENANCE.md).
module

public import Mathlib

@[expose] public section

/-! # The complement of a subspace for the dot product -/

/-- The vectors whose dot product `∑ i, v i * w i` with every vector of `V` is zero. Nothing is conjugated. -/
def Submodule.perp {n R : Type*} [Fintype n] [CommSemiring R] (V : Submodule R (n → R)) : Submodule R (n → R) :=
  V.orthogonalBilin (dotProductBilin R R)
