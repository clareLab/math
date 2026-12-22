module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0053

abbrev Literal (n : ℕ) := Fin n × Bool

abbrev Clause (n : ℕ) := List (Literal n)

abbrev CNF (n : ℕ) := List (Clause n)

def Satisfies {n : ℕ} (a : Fin n → Bool) (F : CNF n) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2

def Unsatisfiable {n : ℕ} (F : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ¬ Satisfies a F

def WidthAtMost {n : ℕ} (F : CNF n) (d : ℕ) : Prop :=
  ∀ c ∈ F, c.length ≤ d

def occurrences {n : ℕ} (F : CNF n) (x : Fin n) : ℕ :=
  (F.map fun c => c.countP fun l => l.1 = x).sum

def OccurrencesAtMost {n : ℕ} (F : CNF n) (d : ℕ) : Prop :=
  ∀ x : Fin n, occurrences F x ≤ d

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

def rounds {n : ℕ} (F : CNF n) (k : ℕ) : ℕ → Family n
  | 0 => consistencyClosure k (partialSolutions F k)
  | r + 1 => consistencyClosure k (integerFilter k (rounds F k r))

def operator {n : ℕ} (k : ℕ) (S : Family n) : Family n :=
  fun C s => S C s ∧ IntegerExtendable k S C s ∧
    (C.card < k → ∀ x : Fin n, ∃ s' : Partial (insert x C),
      S (insert x C) s' ∧ restrict (Finset.subset_insert x C) s' = s)

def embedClause {n : ℕ} (m : ℕ) (c : Clause n) : Clause (n + m) :=
  c.map fun l => (Fin.castAdd m l.1, l.2)

def extend {n m : ℕ} (F : CNF n) (G : CNF (n + m)) : CNF (n + m) :=
  F.map (embedClause m) ++ G

def BoundedDefinitions (n m b : ℕ) (G : CNF (n + m)) : Prop :=
  ∃ (B : Fin m → Finset (Fin n)) (f : Fin m → (Fin n → Bool) → Bool),
    (∀ j, (B j).card ≤ b) ∧
    (∀ j (x x' : Fin n → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x') ∧
    ∀ x : Fin n → Bool, Satisfies (Fin.append x fun j => f j x) G

namespace Statements

/-- R0114 Round hierarchy in width three for every k ≥ 3: for all k ≥ 3, t ≥ 1 and N ≥ 1200k there
  is an unsatisfiable CNF of width at most 3, each variable occurring at most 5 times, with between
  tN² and 2¹⁸·tN² variables and clauses, whose round t − 1 of R0034 and iterate t − 1 of the
  operator of R0103 on the partial assignments of at most k variables that satisfy every clause they
  cover are nonempty, also after adding any clauses that hold whenever each new variable equals a
  fixed function of at most N/(1200k) original variables, and whose round t and iterate t are empty,
  also after adding any clauses on the original and any new variables -/
def WidthThreeRoundHierarchy : Prop :=
  ∀ k t N : ℕ, 3 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      t * N ^ 2 ≤ F.length ∧ F.length ≤ 2 ^ 18 * (t * N ^ 2) ∧
      ¬ Vanishes (rounds F k (t - 1)) ∧ Vanishes (rounds F k t) ∧
      ¬ Vanishes ((operator k)^[t - 1] (partialSolutions F k)) ∧
      Vanishes ((operator k)^[t] (partialSolutions F k)) ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ Vanishes (rounds (extend F G) k (t - 1)) ∧
          ¬ Vanishes ((operator k)^[t - 1] (partialSolutions (extend F G) k))) ∧
      ∀ (m : ℕ) (G : CNF (n + m)),
        Vanishes (rounds (extend F G) k t) ∧
          Vanishes ((operator k)^[t] (partialSolutions (extend F G) k))

end Statements

end B0053
