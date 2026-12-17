import B0004.Statements.Construction

namespace B0004.Statements

def CompilerCSP : Prop :=
  ∀ (P : CSP) (e : ℕ), 2 * P.w ≤ e →
    (reduceCSP P e).Exact3 ∧ ((reduceCSP P e).Sat ↔ P.Sat) ∧
      (reduceCSP P e).beta * 2 ^ e ≤ 1 ∧ (P.cons = [] → (reduceCSP P e).beta = 0) ∧
      (reduceCSP P e).card ≤ 1024 * (P.cons.length + 1) * 2 ^ e ∧
      (P.cons ≠ [] → 2 ^ e ≤ (reduceCSP P e).card)

/-- R0012 NP-hardness of exact 3-SAT under a near-independence promise: for every eps > 0 an
  explicit satisfiability-preserving reduction from 3-SAT to exact 3-CNFs whose uniform law on
  satisfying assignments has single and pairwise biases at most M^(-1+eps), M the number of
  clauses -/
def SmallBiasHardness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, ∀ H : SAT3,
    (reduceSAT a H).Exact3 ∧ ((reduceSAT a H).Sat ↔ H.Sat) ∧
      (reduceSAT a H).beta ≤ ((reduceSAT a H).card : ℝ) ^ (-1 + ε) ∧
      (reduceSAT a H).card ≤ 2 ^ (16 + 11 * a) * (H.clauses.length + 1) ^ (a + 1)

/-- R0013 Parameterised reduction from k-Clique to exact 3-SAT with single and pairwise solution
  biases at most C log2(M+2)/M and at most 2^(14+a k^2) (k^2+1) (N+1)^4 clauses -/
def CliqueToLogBias : Prop :=
  ∀ C : ℝ, 0 < C → ∃ a : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ),
    (reduceClique a G k).Exact3 ∧ ((reduceClique a G k).Sat ↔ HasClique G k) ∧
      (reduceClique a G k).beta ≤
        C * Real.logb 2 ((reduceClique a G k).card + 2) / (reduceClique a G k).card ∧
      (reduceClique a G k).card ≤
        2 ^ (14 + a * (k * k)) * (k * k + 1) * (N + 1) ^ 4

/-- R0014 For every monotone unbounded f there is a function h such that the construction
  maps a graph on N vertices and a parameter k to an exact 3-CNF with M ≤ h(k) (N+1)^4 clauses.
  The formula is satisfiable exactly when the graph has a k-clique, and its single and pairwise
  solution biases are at most f(M)/M. The theorem does not require f or h to be computable -/
def CliqueToSlowBias : Prop :=
  ∀ (f : ℕ → ℕ) (hf : ∀ c, ∃ M, c ≤ f M), Monotone f → ∃ h : ℕ → ℕ,
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ),
      (reduceSlow f hf G k).Exact3 ∧ ((reduceSlow f hf G k).Sat ↔ HasClique G k) ∧
        (reduceSlow f hf G k).beta ≤
          (f (reduceSlow f hf G k).card : ℝ) / (reduceSlow f hf G k).card ∧
        (reduceSlow f hf G k).card ≤ h k * (N + 1) ^ 4

end B0004.Statements
