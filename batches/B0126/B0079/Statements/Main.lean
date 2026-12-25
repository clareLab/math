module

public import B0073.Statements.Main
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace B0079

open B0073
open scoped ENNReal

namespace Statements

universe u

/-- R0178 Separation of the first n prime characteristics from characteristic zero by one undirected
  network: for every n ≥ 1 there is a simple undirected network with unit edge capacities shared by
  both directions and multiple-unicast sessions between pairwise distinct leaf terminals whose
  linear coding capacity over every field whose characteristic is one of the first n primes is 1
  and is attained, and over every field of characteristic zero is at most 2^(−n) -/
def FirstPrimesSeparation : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ N : Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    ∀ (K : Type u) [Field K],
      ((∃ i < n, CharP K (Nat.nth Nat.Prime i)) →
        N.linearCodingCapacity K = 1 ∧ ∃ m, 0 < m ∧ N.AchievesRate K m m) ∧
      (CharZero K → N.linearCodingCapacity K ≤ (2 ^ n)⁻¹)

end Statements

end B0079
