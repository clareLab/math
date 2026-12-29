module

public import B0188.LinearAlgebra.ElementaryExponents
public import B0188.LinearAlgebra.ReducedImage
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

namespace B0188

open Module

universe u v w

def HasElementaryExponents {R : Type u} [CommRing R] {ι : Type v} {κ : Type w} [Fintype κ]
    (s : R) (A : Matrix ι κ R) (e : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (b : Basis.SmithNormalForm (LinearMap.range A.mulVecLin) ι n) (d : Fin n → ℕ),
    (∀ i, Associated (b.a i) (s ^ d i)) ∧ e = Finset.univ.val.map d

end B0188
