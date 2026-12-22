module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace B0026.Statements

def Full {b n : ℕ} (S : Finset (Fin b × Fin n)) : Prop :=
  ∀ i, ∃ x, (i, x) ∈ S

def Partitions {b n : ℕ} (d : ℕ)
    (P : Finset (Finset (Fin b × Fin n) × Finset (Fin b × Fin n))) : Prop :=
  (∀ I ∈ P, Full I.1 ∧ I.1 ⊆ I.2 ∧ d ≤ I.2.card) ∧
    ∀ S, Full S → ∃! I, I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2

/-- R0066 Sets meeting each of b blocks of n points partition into intervals with upper ends of at
  least d points exactly when 2d ≤ b(n + 1): for all natural numbers n ≥ 1, b and d, the family of
  subsets of {0, …, b−1} × {0, …, n−1} that meet every block {i} × {0, …, n−1} can be partitioned
  into intervals [L, U] = {S : L ⊆ S ⊆ U} with |U| ≥ d if and only if 2d ≤ b(n + 1) -/
def IntervalDepth : Prop :=
  ∀ n b d : ℕ, 0 < n → ((∃ P, Partitions (b := b) (n := n) d P) ↔ 2 * d ≤ b * (n + 1))

end B0026.Statements
