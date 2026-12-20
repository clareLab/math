module

public import B0021.Statements.Basic
public import Mathlib.Algebra.Field.Defs

@[expose] public section

namespace B0028.Statements

open B0021.Statements

universe u v

/-- R0069 Conversion rate at least 1/6 between tensors that no grouping distinguishes: for every
  field K and all four-party tensors S and T over K with a common finite local index set I, that is
  maps from I^4 to K, with the parties numbered 0, 1, 2 and 3, that agree up to a permutation of
  each group's local basis under every merging of the four parties into fewer groups, that is for
  every map c from {0, 1, 2, 3} to itself that is not injective there are bijections σ_b of the set
  of maps from c^(-1)(b) to I, one for each b in {0, 1, 2, 3}, such that T(x) = S(y) for every x in
  I^4, where y restricted to c^(-1)(b) is σ_b applied to x restricted to c^(-1)(b); the m-th tensor
  power of a tensor P with local index set X is the tensor with local index set X^m whose entry at
  (x_0, x_1, x_2, x_3) is the product over k < m of P(x_0(k), x_1(k), x_2(k), x_3(k)), and a tensor
  P with finite local index set X restricts to a tensor Q with local index set Y when there are
  maps A_0, A_1, A_2 and A_3 from Y × X to K such that Q(y) is the sum over x in X^4 of A_0(y_0,
  x_0) A_1(y_1, x_1) A_2(y_2, x_2) A_3(y_3, x_3) P(x) for every y in Y^4; then for every n ≥ 1 both
  the (6n + 13)-th and the (7n + 3)-th tensor powers of S restrict to the n-th tensor power of T,
  and both conversion rates of the pair, the supremum in [0, ∞] of h/m over m ≥ 1 and h for which
  the m-th tensor power of one tensor restricts to the h-th tensor power of the other, are at least
  1/6 -/
def RateSixth : Prop :=
  ∀ (K : Type v) [Field K] (I : Type u) [Fintype I] (S T : Tensor I K),
    (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) →
      (∀ n : ℕ, 0 < n →
        Restricts (tensorPower S (6 * n + 13)) (tensorPower T n) ∧
        Restricts (tensorPower S (7 * n + 3)) (tensorPower T n)) ∧
      1 / 6 ≤ conversionRate S T ∧ 1 / 6 ≤ conversionRate T S

end B0028.Statements
