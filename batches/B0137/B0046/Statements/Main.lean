module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0046

abbrev Literal (n : ℕ) := Fin n × Bool

abbrev Clause (n : ℕ) := List (Literal n)

abbrev CNF (n : ℕ) := List (Clause n)

abbrev Partial {n : ℕ} (U : Finset (Fin n)) := {x // x ∈ U} → Bool

def restrict {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (s : Partial W) : Partial U :=
  fun x => s ⟨x.1, h x.2⟩

def PartialSatisfies {n : ℕ} (F : CNF n) (U : Finset (Fin n)) (s : Partial U) : Prop :=
  ∀ c ∈ F, ∀ hc : (∀ l ∈ c, l.1 ∈ U), ∃ l, ∃ hl : l ∈ c, s ⟨l.1, hc l hl⟩ = l.2

abbrev Family (n : ℕ) := (U : Finset (Fin n)) → Partial U → Prop

def partialSolutions {n : ℕ} (F : CNF n) (k : ℕ) : Family n :=
  fun U s => U.card ≤ k ∧ PartialSatisfies F U s

def Subfamily {n : ℕ} (S T : Family n) : Prop :=
  ∀ U s, S U s → T U s

def Vanishes {n : ℕ} (S : Family n) : Prop :=
  ∀ U s, ¬ S U s

def DownwardClosed {n : ℕ} (S : Family n) : Prop :=
  ∀ (U W : Finset (Fin n)) (h : U ⊆ W) (s : Partial W), S W s → S U (restrict h s)

def Forth {n : ℕ} (k : ℕ) (S : Family n) : Prop :=
  ∀ (U : Finset (Fin n)) (s : Partial U), S U s → U.card < k → ∀ x : Fin n,
    ∃ s' : Partial (insert x U), S (insert x U) s' ∧
      restrict (Finset.subset_insert x U) s' = s

def Consistent {n : ℕ} (k : ℕ) (S : Family n) : Prop :=
  DownwardClosed S ∧ Forth k S

def consistencyClosure {n : ℕ} (k : ℕ) (S : Family n) : Family n :=
  fun U s => ∃ T : Family n, Subfamily T S ∧ Consistent k T ∧ T U s

def marginal {n : ℕ} {U W : Finset (Fin n)} (h : U ⊆ W) (r : Partial W → ℤ)
    (s : Partial U) : ℤ :=
  ∑ w : Partial W, if restrict h w = s then r w else 0

def IntegerExtendable {n : ℕ} (k : ℕ) (S : Family n) (C : Finset (Fin n))
    (s : Partial C) : Prop :=
  ∃ r : (U : Finset (Fin n)) → Partial U → ℤ,
    (∀ U t, r U t ≠ 0 → S U t) ∧
    (∀ t, r C t = if t = s then 1 else 0) ∧
    ∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W)

def integerFilter {n : ℕ} (k : ℕ) (S : Family n) : Family n :=
  fun U s => S U s ∧ IntegerExtendable k S U s

def CohomologicallyConsistent {n : ℕ} (F : CNF n) (k : ℕ) : Prop :=
  ∃ S : Family n, Subfamily S (partialSolutions F k) ∧ (∃ U s, S U s) ∧ Consistent k S ∧
    ∀ U s, S U s → IntegerExtendable k S U s

def rounds {n : ℕ} (F : CNF n) (k : ℕ) : ℕ → Family n
  | 0 => consistencyClosure k (partialSolutions F k)
  | r + 1 => consistencyClosure k (integerFilter k (rounds F k r))

def operator {n : ℕ} (k : ℕ) (S : Family n) : Family n :=
  fun C s => S C s ∧ IntegerExtendable k S C s ∧
    (C.card < k → ∀ x : Fin n, ∃ s' : Partial (insert x C),
      S (insert x C) s' ∧ restrict (Finset.subset_insert x C) s' = s)

namespace Statements

/-- R0102 Synchronous rounds of cohomological k-consistency are constant from round
  1 + Σ_{j<k} C(n, j) on: for every CNF on n variables and every k, with D = Σ_{j<k} C(n, j), every
  round r ≥ D + 1 of R0034 equals round D + 1, and round D + 1 is empty exactly when cohomological
  k-consistency rejects the CNF -/
def SynchronousRoundsStabilise : Prop :=
  ∀ (n : ℕ) (F : CNF n) (k : ℕ),
    (∀ r : ℕ, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      rounds F k r = rounds F k (∑ j ∈ Finset.range k, n.choose j + 1)) ∧
    (Vanishes (rounds F k (∑ j ∈ Finset.range k, n.choose j + 1)) ↔
      ¬ CohomologicallyConsistent F k)

/-- R0103 Iterates of the cohomological k-consistency operator are constant from iterate
  1 + Σ_{j<k} C(n, j) on: for every CNF on n variables and every k, let the operator keep a member s
  on U of a family exactly when s passes ℤ-affine k-consistency on the family pinned at s and, in
  case U has fewer than k variables, s is the restriction of a member on U ∪ {x} for each
  variable x; with D = Σ_{j<k} C(n, j), every iterate r ≥ D + 1 of the operator on the partial
  assignments of at most k variables that satisfy every clause they cover equals iterate D + 1, and
  iterate D + 1 is empty exactly when cohomological k-consistency rejects the CNF -/
def OperatorIteratesStabilise : Prop :=
  ∀ (n : ℕ) (F : CNF n) (k : ℕ),
    (∀ r : ℕ, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      (operator k)^[r] (partialSolutions F k) =
        (operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (partialSolutions F k)) ∧
    (Vanishes ((operator k)^[∑ j ∈ Finset.range k, n.choose j + 1] (partialSolutions F k)) ↔
      ¬ CohomologicallyConsistent F k)

end Statements

end B0046
