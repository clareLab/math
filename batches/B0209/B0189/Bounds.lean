module

public import B0189.Statements.Main

@[expose] public section

namespace B0189.Statements

open Matrix

def FractionalHaemersMonotone : Prop :=
  ∀ G H, IdempotentCohomomorphism G H → fractionalHaemersBound ℂ G ≤ fractionalHaemersBound ℂ H

def RelativeHaemers : Prop :=
  ∀ G,
    let c := relativeCapacity ClassicalCohomomorphism (fractionalHaemersBound ℂ) G
    IsLeast (dominatedValues ClassicalCohomomorphism (fractionalHaemersBound ℂ) G) c ∧
    IsLeast (dominatedValues QuantumCohomomorphism (fractionalHaemersBound ℂ) G) c ∧
    ∀ R g, (R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism) →
      (g = fractionalHaemersBound ℂ ∨ g = haemersBound) → relativeCapacity R g G = c

end B0189.Statements
