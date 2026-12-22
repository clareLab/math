module

public import B0021.Statements.Basic
public import Mathlib.Algebra.Field.Defs

@[expose] public section

namespace B0028.Statements

open B0021.Statements

universe u v

/-- R0069 Conversion rate at least 1/6 between tensors that no grouping distinguishes: for every
  field K, every finite set I and all tensors S and T in (K^I)^{⊗4} such that, under every merging
  of the four parties into at most three groups, T arises from S by a permutation of the product
  basis of each group, for every n ≥ 1 both the (6n + 13)-th and the (7n + 3)-th Kronecker powers of
  S restrict to the n-th Kronecker power of T, and the conversion rates sup{h/m : m ≥ 1, S^{⊠m}
  restricts to T^{⊠h}} and sup{h/m : m ≥ 1, T^{⊠m} restricts to S^{⊠h}} are both at least 1/6 -/
def RateSixth : Prop :=
  ∀ (K : Type v) [Field K] (I : Type u) [Fintype I] (S T : Tensor I K),
    (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) →
      (∀ n : ℕ, 0 < n →
        Restricts (tensorPower S (6 * n + 13)) (tensorPower T n) ∧
        Restricts (tensorPower S (7 * n + 3)) (tensorPower T n)) ∧
      1 / 6 ≤ conversionRate S T ∧ 1 / 6 ≤ conversionRate T S

end B0028.Statements
