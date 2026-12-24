module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace B0097.Statements

open Finset

def Meets {α : Type} [DecidableEq α] {k : ℕ} (A : Fin k → Finset α) (B S : Finset α) : Prop :=
  (S ∩ B).Nonempty ∨ ∀ i, (S ∩ A i).Nonempty

def Ground {α : Type} [DecidableEq α] {k : ℕ} (A : Fin k → Finset α) (B : Finset α) :
    Finset α :=
  univ.biUnion A ∪ B

def Partitions {α : Type} [DecidableEq α] (F : Finset α → Prop) (N : Finset α) (q : ℕ)
    (P : Finset (Finset α × Finset α)) : Prop :=
  (∀ I ∈ P, I.1 ⊆ I.2 ∧ I.2 ⊆ N ∧ q ≤ I.2.card ∧ ∀ S, I.1 ⊆ S → S ⊆ I.2 → F S) ∧
    ∀ S, S ⊆ N → F S → ∃! I, I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2

/-- R0225 Two lower bounds for interval partitions of the sets meeting a set or each of disjoint
  blocks: for every type α with decidable equality, pairwise disjoint finite sets A_0, …, A_{k−1} of
  elements of α and every finite set B disjoint from each A_i, the family of the sets S ⊆ A_0 ∪ … ∪
  A_{k−1} ∪ B that meet B or meet every A_i can be partitioned into intervals [L, U] with |U| ≥
  ⌈(|A_0| + … + |A_{k−1}| + |B|)/2⌉, and into intervals with |U| ≥ ⌈|A_0|/2⌉ + … + ⌈|A_{k−1}|/2⌉ +
  max(⌈|B|/2⌉ − 1, 0) -/
def IntervalPartitionBounds : Prop :=
  ∀ (α : Type) [DecidableEq α] (k : ℕ) (A : Fin k → Finset α) (B : Finset α),
    Pairwise (fun i j => Disjoint (A i) (A j)) → (∀ i, Disjoint (A i) B) →
      (∃ P, Partitions (Meets A B) (Ground A B) (((∑ i, (A i).card) + B.card + 1) / 2) P) ∧
      ∃ P, Partitions (Meets A B) (Ground A B)
        ((∑ i, ((A i).card + 1) / 2) + ((B.card + 1) / 2 - 1)) P

/-- R0226 Interval partitions of the sets meeting a set or both of two blocks with upper ends of at
  least ⌊n/2⌋ + 1 points under a parity condition, and none with ⌊n/2⌋ + 2 under a count of
  three-element sets: for every type α with decidable equality and pairwise disjoint finite sets
  A_0, A_1, B of elements of α, with a = |A_0|, b = |A_1|, m = |B|, n = a + b + m and h = ⌊n/2⌋, the
  family of the sets S ⊆ A_0 ∪ A_1 ∪ B that meet B or meet both A_0 and A_1 can be partitioned into
  intervals [L, U] with |U| ≥ h + 1 if n is odd or if a ≠ b and min(a, b) is odd, and cannot be
  partitioned into intervals with |U| ≥ h + 2 if C(n, 3) + m·C(h + 1, 2) + h·(C(a, 2) + C(b, 2)) <
  C(a, 3) + C(b, 3) + h·C(n, 2) -/
def TwoBlocksBounds : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Fin 2 → Finset α) (B : Finset α) (a b m n h : ℕ),
    Disjoint (A 0) (A 1) → (∀ i, Disjoint (A i) B) →
    (A 0).card = a → (A 1).card = b → B.card = m → n = a + b + m → h = n / 2 →
    ((n % 2 = 1 ∨ (min a b % 2 = 1 ∧ a ≠ b)) →
      ∃ P, Partitions (Meets A B) (Ground A B) (h + 1) P) ∧
    (n.choose 3 + m * (h + 1).choose 2 + h * (a.choose 2 + b.choose 2) <
        a.choose 3 + b.choose 3 + h * n.choose 2 →
      ∀ P, ¬ Partitions (Meets A B) (Ground A B) (h + 2) P)

end B0097.Statements
