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

/-- R0066 The full sets of b blocks of n points split into intervals whose upper ends have at
  least d points exactly when 2d ≤ b(n + 1): for all natural numbers n ≥ 1, b and d, take the
  ground set of the b·n points (i, x) with i in {0, …, b−1}, the block of the point, and x in
  {0, …, n−1}; a set of points is full if it contains a point of every block; for sets L ⊆ U
  of points the interval [L, U] consists of all sets S with L ⊆ S ⊆ U; a partition of the
  full sets into intervals whose upper ends have at least d points is a finite set P of pairs
  (L, U) of sets of points such that every pair in P has L full, L ⊆ U and at least d points
  in U, and for every full set S exactly one pair (L, U) in P has L ⊆ S ⊆ U; such a
  partition exists if and only if 2d ≤ b(n + 1) -/
def IntervalDepth : Prop :=
  ∀ n b d : ℕ, 0 < n → ((∃ P, Partitions (b := b) (n := n) d P) ↔ 2 * d ≤ b * (n + 1))

end B0026.Statements
