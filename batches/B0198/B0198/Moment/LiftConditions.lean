module

public import B0198.Moment.Supports

@[expose] public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum}

def liftableGenerating (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) : Prop :=
  a ∈ LowGood D X ∧ IsGenerating D.L D.ρ D.S D.C a ∧
    ∃ c ∈ representatives d 3 a, IsFull d 3 X a c ∧
      (∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) ∧ ∀ j, 3 ≤ j → HasLift d 3 j a c

end B0198.Moment
