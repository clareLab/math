module

public import B0023.Statements.Basic

@[expose] public section

namespace B0023.Statements

/-- R0063 Proper stable compression of tuples of point functions needs exactly ⌈b(n−1)/2⌉ examples:
  for all natural numbers n ≥ 1, b and k, the class of functions to {true, false} on b disjoint
  copies of {0, …, n−1} that are true at exactly one point of each copy has a proper stable
  compression scheme of size k if and only if b(n−1) ≤ 2k; here such a scheme sends each realisable
  sample s to a subsample κ(s) of at most k examples and to some ρ(s) in the class consistent with
  s, with ρ(t) = ρ(s) whenever κ(s) ⊆ t ⊆ s -/
def ProperStableCompression : Prop :=
  ∀ n b k : ℕ, 0 < n →
    (Nonempty (Compression (Fin b) (point (X := Fin n)) k) ↔ b * (n - 1) ≤ 2 * k)

end B0023.Statements
