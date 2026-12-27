module

public import GroupApproximation.PropertyT.FinitelyGeneratedRing
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace B0080

open GroupApproximation

theorem isFinitelyGeneratedRing_zmod (ℓ : ℕ) (G : Type*) [Group G] (h : Group.FG G) :
    IsFinitelyGeneratedRing (MonoidAlgebra (ZMod ℓ) G) := by
  have : Monoid.FG G := h
  rw [isFinitelyGeneratedRing_iff_finiteType_zmod ℓ]
  convert MonoidAlgebra.finiteType_of_fg (R := ZMod ℓ) (M := G)

end B0080
