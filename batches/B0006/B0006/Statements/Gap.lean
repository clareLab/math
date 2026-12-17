module

public import B0006.Statements.Resolution

@[expose] public section

namespace B0006.Statements

inductive Syntactic (D : Family) : Formula → Prop
  | cut {T : Term} {B C : Formula} (left : insert T B ∈ D)
      (right : asDNF (T.image opposite) ∪ C ∈ D) : Syntactic D (B ∪ C)
  | introAnd {A : Formula} {T U : Term} (left : insert T A ∈ D) (right : insert U A ∈ D) :
      Syntactic D (insert (T ∪ U) A)
  | elimAnd {A : Formula} {T U : Term} (src : insert T A ∈ D) (sub : U ⊆ T) :
      Syntactic D (insert U A)
  | weaken {A B : Formula} (src : A ∈ D) (sub : A ⊆ B) : Syntactic D B

/-- R0021 Constant-space time-space gap for semantic k-DNF resolution: for every k ≥ 1 and every
  large enough constant formula space s there are a larger constant space s' and constants a,
  b, c such that for every n some CNF with between (n+1)/(3(k+1)) and a(n+1) clauses of width
  at most 3(k+1) makes every semantic R(k) refutation in space s use more than n²/4 axiom
  downloads, while resolution with weakening refutes it in space s with length at most b(n+1)²
  and in space s' with length at most c(n+1) -/
def TimeSpaceGap : Prop :=
  ∀ k : Nat, 0 < k →
    ∃ threshold : Nat, ∀ s ≥ threshold, ∃ large a b c : Nat, s < large ∧
      ∀ n : Nat, ∃ Q : BlockCNF,
        (n + 1 ≤ Q.card * (3 * (k + 1)) ∧ Q.card ≤ a * (n + 1)) ∧
        (∀ C ∈ Q, ProperClause C ∧ C.card ≤ 3 * (k + 1)) ∧
        (∀ d l, Refutes Q k s Semantic d l → n * n < 4 * d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntactic d l ∧ l ≤ b * (n + 1) ^ 2) ∧
        (∀ t d l, Refutes Q k t Semantic d l → n + 1 ≤ 4 * d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 large Syntactic d l ∧ l ≤ c * (n + 1))

end B0006.Statements
