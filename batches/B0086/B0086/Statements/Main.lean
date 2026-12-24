module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0086

universe u v w

inductive DecisionTree (σ : Type u) (K : Type v) (O : Type w) [CommSemiring K] :
    Type (max u v w)
  | leaf : O → DecisionTree σ K O
  | node : MvPolynomial σ K → DecisionTree σ K O → DecisionTree σ K O → DecisionTree σ K O

namespace DecisionTree

variable {σ : Type u} {K : Type v} {O : Type w} [CommSemiring K]

open scoped Classical in
noncomputable def output : DecisionTree σ K O → (σ → K) → O
  | leaf o, _ => o
  | node P t₀ t₁, x => if MvPolynomial.eval x P = 0 then t₀.output x else t₁.output x

open scoped Classical in
noncomputable def cost : DecisionTree σ K O → (σ → K) → ℕ
  | leaf _, _ => 0
  | node P t₀ t₁, x =>
      if MvPolynomial.eval x P = 0 then t₀.cost x else P.totalDegree + t₁.cost x

def AffineTests : DecisionTree σ K O → Prop
  | leaf _ => True
  | node P t₀ t₁ => P.totalDegree ≤ 1 ∧ t₀.AffineTests ∧ t₁.AffineTests

end DecisionTree

def boundedSumCount (q d m : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin d → Fin q => ∑ i, (a i : ℕ) ≤ m).card

namespace Statements

/-- R0192 Interpolation on sets separated by a zero-test decision tree with degree costs: for every
  field K, every type σ, every type O, every decision tree T on K^σ with leaves in O that at each
  internal node tests whether P(x) = 0 for a polynomial P ∈ K[σ], the cost of T at x being the sum
  of the total degrees of the tested P with P(x) ≠ 0 on the path of x, every m and every finite set
  S ⊆ K^σ on which the output of T is injective and the cost of T is at most m, every function
  f : K^σ → K agrees on S with a polynomial of total degree at most m -/
def InterpolationOnSeparatedSets : Prop :=
  ∀ (K σ O : Type u) [Field K] (T : DecisionTree σ K O) (m : ℕ) (S : Finset (σ → K)),
    Set.InjOn T.output S → (∀ s ∈ S, T.cost s ≤ m) →
      ∀ f : (σ → K) → K, ∃ P : MvPolynomial σ K, P.totalDegree ≤ m ∧
        ∀ s ∈ S, MvPolynomial.eval s P = f s

open scoped Classical in
/-- R0193 Number of outputs of a zero-test decision tree with degree costs at points of bounded
  cost: for every finite field K with q elements, every type O, every d, every decision tree T on
  K^d with leaves in O as in R0192 and every m, the output of T takes at most V_q(d,m) values on the
  points of K^d where the cost of T is at most m, where V_q(d,m) is the number of
  a ∈ {0, …, q − 1}^d with a_1 + ⋯ + a_d ≤ m -/
def OutputCountBound : Prop :=
  ∀ (K O : Type u) [Field K] [Fintype K] (d : ℕ) (T : DecisionTree (Fin d) K O) (m : ℕ),
    ((Finset.univ.filter fun x => T.cost x ≤ m).image T.output).card ≤
      boundedSumCount (Fintype.card K) d m

/-- R0194 A zero-test decision tree with affine tests attains the output bound at every cost bound:
  for every finite field K with q elements, every d and every bijection ι : K → {0, …, q − 1}, some
  decision tree on K^d with leaves in K^d as in R0192 whose tests have total degree at most 1 has
  output x and cost ι(x_1) + ⋯ + ι(x_d) at every x ∈ K^d, hence cost at most m at exactly V_q(d,m)
  points, for every m, with V_q(d,m) as in R0193 -/
def AffineTestTreeOptimal : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (d : ℕ) (ι : K ≃ Fin (Fintype.card K)),
    ∃ T : DecisionTree (Fin d) K (Fin d → K), T.AffineTests ∧ (∀ x, T.output x = x) ∧
      (∀ x, T.cost x = ∑ i, (ι (x i) : ℕ)) ∧
      ∀ m, (Finset.univ.filter fun x => T.cost x ≤ m).card =
        boundedSumCount (Fintype.card K) d m

open scoped Classical in
/-- R0195 One bit of advice between two zero-test decision trees at most doubles the points
  identified within each cost bound, attained by affine tests: for every finite field K with q
  elements and every d, for any two decision trees T_0, T_1 on K^d with leaves in K^d as in R0192,
  every map β : K^d → {0, 1} and every m, at most min(q^d, 2V_q(d,m)) points x ∈ K^d have output x
  and cost at most m in T_{β(x)}, with V_q(d,m) as in R0193; and some two such trees whose tests
  have total degree at most 1 both have output x at every x ∈ K^d, with costs adding up to d(q − 1)
  at every point, such that for every m exactly min(q^d, 2V_q(d,m)) points x have the smaller of
  their two costs at most m -/
def OneBitAdvice : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (d : ℕ),
    (∀ (T : Bool → DecisionTree (Fin d) K (Fin d → K)) (β : (Fin d → K) → Bool) (m : ℕ),
      (Finset.univ.filter fun x => (T (β x)).output x = x ∧ (T (β x)).cost x ≤ m).card ≤
        min (Fintype.card K ^ d) (2 * boundedSumCount (Fintype.card K) d m)) ∧
    ∃ T₀ T₁ : DecisionTree (Fin d) K (Fin d → K), T₀.AffineTests ∧ T₁.AffineTests ∧
      (∀ x, T₀.output x = x) ∧ (∀ x, T₁.output x = x) ∧
      (∀ x, T₀.cost x + T₁.cost x = d * (Fintype.card K - 1)) ∧
      ∀ m, (Finset.univ.filter fun x => min (T₀.cost x) (T₁.cost x) ≤ m).card =
        min (Fintype.card K ^ d) (2 * boundedSumCount (Fintype.card K) d m)

/-- R0196 Least total cost of a zero-test decision tree with degree costs that identifies every
  point: for every finite field K with q elements and every d, every decision tree on K^d with
  leaves in K^d as in R0192 that has output x at every x ∈ K^d has costs summing over K^d to at
  least d(q − 1)q^d/2 and cost at least d(q − 1) at some point, and some such tree whose tests have
  total degree at most 1 has costs summing over K^d to exactly d(q − 1)q^d/2 -/
def TotalCostBound : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (d : ℕ),
    (∀ T : DecisionTree (Fin d) K (Fin d → K), (∀ x, T.output x = x) →
      d * (Fintype.card K - 1) * Fintype.card K ^ d ≤ 2 * ∑ x, T.cost x ∧
      ∃ x, d * (Fintype.card K - 1) ≤ T.cost x) ∧
    ∃ T : DecisionTree (Fin d) K (Fin d → K), T.AffineTests ∧ (∀ x, T.output x = x) ∧
      2 * ∑ x, T.cost x = d * (Fintype.card K - 1) * Fintype.card K ^ d

end Statements

end B0086
