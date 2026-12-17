module

public import B0009.Statements.Basic

@[expose] public section

namespace B0009.Statements

/-- R0031 Tight length-space trade-off for resolution: for a constant C and all 1 ≤ r ≤ n some
  CNF with Θ(rn) clauses of width at most 6 has refutations in formula space s taking Θ(rn²/s)
  axiom downloads and length for every C ≤ s ≤ r/12, and Θ(rn) in space Cr, lower bounds
  holding for every semantic R(1) refutation and upper bounds attained by resolution with
  weakening -/
def ResolutionCurve : Prop :=
  ∃ C K : Nat, 0 < C ∧ ∀ r n : Nat, 0 < r → r ≤ n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, C ≤ s → 12*s ≤ r →
      (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
      (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ K * (r*n*n))) ∧
    (∃ d l, Refutes Q 1 (C*r) Syntax d l ∧ l ≤ K * (2*r*n+1))

/-- R0032 Tight cumulative-space curve for resolution: for a constant C and all 1 ≤ r ≤ n with
  rn ≥ 3 some CNF with Θ(rn) clauses of width at most 6 has least cumulative space (the sum
  over all steps of the number of formulas held) Θ(rn²) at every peak formula space C ≤ s ≤
  r/4, where the length is Θ(rn²/s), and Θ(r²n) over all peaks, attained at peak Cr, lower
  bounds holding for every semantic R(1) refutation and upper bounds attained by resolution
  with weakening -/
def CumulativeCurve : Prop :=
  ∃ C K : Nat, 0 < C ∧ ∀ r n : Nat, 0 < r → r ≤ n → 3 ≤ r*n → ∃ Q : BlockCNF,
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1)*64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l z, Cumulative Q 1 s Semantic d l z →
      r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, C ≤ s → 4*s ≤ r →
      (∀ d l z, Cumulative Q 1 s Semantic d l z →
        r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
      (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
        s*l ≤ K * (r*n*n) ∧ z ≤ K * (r*n*n))) ∧
    (∃ d l z, Cumulative Q 1 (C*r) Syntax d l z ∧
      l ≤ K * (r*n) ∧ z ≤ K * (r*r*n))

/-- R0033 Simultaneous length and cumulative-space gain from relaxing peak space by a constant
  factor: for a constant C, every peak formula space s ≥ C and every factor g there are
  arbitrarily large CNFs of width at most 6 refutable by resolution with weakening in peak
  space s that have such a refutation in peak space 4Cs whose length and cumulative space are
  below 1/g of the axiom downloads and of the cumulative space of every semantic R(1)
  refutation in peak space s -/
def SimultaneousGain : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ s ≥ C, ∀ gain floor : Nat, ∃ Q : BlockCNF,
    floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∃ d l z, Cumulative Q 1 s Syntax d l z) ∧
    (∃ d l z, Cumulative Q 1 (4*C*s) Syntax d l z ∧
      ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
        gain*l < d' ∧ d' ≤ l' ∧ gain*z < z')

end B0009.Statements
