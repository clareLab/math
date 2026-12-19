module

public import B0023.Main
public import B0027.Statements.Basic

@[expose] public section

namespace B0027
open B0023 B0023.Statements

structure StrongScheme (I X : Type) [Fintype I] [Fintype X] [DecidableEq X] (k : ℕ)
    extends Scheme I X k where
  fixed : ∀ s t, Possible s → (∀ i, keep s i ⊆ t i) → (∀ i, t i ⊆ s i) → keep t = keep s

def StrongSchemeOptimal : Prop :=
  ∀ n b k : ℕ, 0 < n →
    (Nonempty (StrongScheme (Fin b) (Fin n) k) ↔ b * (n - 1) ≤ 2 * k)

end B0027
