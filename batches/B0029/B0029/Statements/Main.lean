module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace B0029.Statements

def Partitions (n d q : ℕ) (P : Finset (Finset ℕ × Finset ℕ)) : Prop :=
  (∀ I ∈ P, d ≤ I.1.card ∧ I.1 ⊆ I.2 ∧ I.2 ⊆ Finset.range n ∧ q ≤ I.2.card) ∧
    ∀ S ⊆ Finset.range n, d ≤ S.card → ∃! I, I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2

/-- R0070 Interval partitions of the sets of at least d of n points with the largest possible upper
  ends when d ≤ 3 or n ≤ d² + 5d + 2: for natural numbers n, d and q, a q-partition is a partition
  of the subsets of {0, …, n−1} with at least d elements into intervals [L, U] with |U| ≥ q; write T
  = d + ⌊(n − d)/(d + 1)⌋; if d ≤ n and a q-partition exists, then q ≤ T; a T-partition exists when
  1 ≤ d ≤ n ≤ d² + 5d + 2, and when 1 ≤ d ≤ 3 and d ≤ n; for all 1 ≤ d ≤ n a q-partition exists for
  q = ⌊n/(d + 3)⌋ + ⌊(d − 1)/2⌋, and for some q with d·(T − q) ≤ 5⌊(n − d)/(d + 1)⌋ + 2d; for all n
  and d ≥ 1 a q-partition exists for q = ⌊2√(n + 1)⌋ − 2 -/
def LayerIntervals : Prop :=
  (∀ n d q : ℕ, d ≤ n → (∃ P, Partitions n d q P) → q ≤ d + (n - d) / (d + 1)) ∧
  (∀ n d : ℕ, 1 ≤ d → d ≤ n → n ≤ d ^ 2 + 5 * d + 2 →
    ∃ P, Partitions n d (d + (n - d) / (d + 1)) P) ∧
  (∀ n d : ℕ, 1 ≤ d → d ≤ 3 → d ≤ n → ∃ P, Partitions n d (d + (n - d) / (d + 1)) P) ∧
  (∀ n d : ℕ, 1 ≤ d → d ≤ n → ∃ P, Partitions n d (n / (d + 3) + (d - 1) / 2) P) ∧
  (∀ n d : ℕ, 1 ≤ d → d ≤ n → ∃ q : ℕ,
    d * (d + (n - d) / (d + 1) - q) ≤ 5 * ((n - d) / (d + 1)) + 2 * d ∧
      ∃ P, Partitions n d q P) ∧
  (∀ n d : ℕ, 1 ≤ d → ∃ P, Partitions n d (Nat.sqrt (4 * (n + 1)) - 2) P)

end B0029.Statements
