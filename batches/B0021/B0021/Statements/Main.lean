module

public import B0021.Statements.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Topology.Order.Real

@[expose] public section

namespace B0021.Statements

open Filter Topology

universe u

/-- R0059 Four-party tensors that no grouping distinguishes, with conversion exponents near 2/3:
  for every n ≥ 1 there are four-party tensors S and T with entries 0 and 1 over a common
  finite local index set such that for every way of merging the four parties into fewer
  groups, S and T agree up to a permutation of each group's local basis, and over every field
  the third tensor power of each restricts to the second tensor power of the other and, for
  every permutation π of the parties and all m and h, if the m-th tensor power of S restricts
  to the h-th tensor power of T with its parties permuted by π then 6nh ≤ (4n + 2)m, and the
  same with S and T exchanged -/
def RateBounds : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (ι : Type) (_ : Fintype ι) (S T : Tensor ι ℕ),
      (∀ x, S x ≤ 1) ∧ (∀ x, T x ≤ 1) ∧
      (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) ∧
      ∀ (K : Type u) [Field K],
        Restricts (tensorPower (castTensor K S) 3) (tensorPower (castTensor K T) 2) ∧
        Restricts (tensorPower (castTensor K T) 3) (tensorPower (castTensor K S) 2) ∧
        ∀ (π : Equiv.Perm (Fin 4)) (m h : ℕ),
          (Restricts (tensorPower (castTensor K S) m)
              (tensorPower (relabel π (castTensor K T)) h) →
            6 * n * h ≤ (4 * n + 2) * m) ∧
          (Restricts (tensorPower (castTensor K T) m)
              (tensorPower (relabel π (castTensor K S)) h) →
            6 * n * h ≤ (4 * n + 2) * m)

/-- R0060 Conversion rate 2/3 between tensors that no grouping distinguishes: there is a
  sequence of pairs of four-party tensors with natural number entries, each pair over a common
  finite local index set and agreeing up to a permutation of each group's local basis under
  every merging of the four parties into fewer groups, such that over every field both
  conversion rates of each pair, the supremum of h/m over m ≥ 1 and h for which the m-th
  tensor power of one tensor restricts to the h-th tensor power of the other, are at least 2/3
  and tend to 2/3, and the best rates over all permutations of the parties of the second
  tensor also tend to 2/3 -/
def RateLimit : Prop :=
  ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k)) (S T : (k : ℕ) → Tensor (ι k) ℕ),
    (∀ k (c : Fin 4 → Fin 4), ¬ Function.Injective c → GroupedEquivalent c (S k) (T k)) ∧
    ∀ (K : Type u) [Field K],
      (∀ k, 2 / 3 ≤ conversionRate (castTensor K (S k)) (castTensor K (T k)) ∧
        2 / 3 ≤ conversionRate (castTensor K (T k)) (castTensor K (S k))) ∧
      Tendsto (fun k => conversionRate (castTensor K (S k)) (castTensor K (T k)))
        atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun k => conversionRate (castTensor K (T k)) (castTensor K (S k)))
        atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
          conversionRate (castTensor K (S k)) (relabel π (castTensor K (T k))))
        atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun k => ⨆ π : Equiv.Perm (Fin 4),
          conversionRate (castTensor K (T k)) (relabel π (castTensor K (S k))))
        atTop (𝓝 (2 / 3))

end B0021.Statements
