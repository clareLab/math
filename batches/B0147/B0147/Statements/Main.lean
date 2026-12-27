module

public import B0089.Statements.Main

@[expose] public section

namespace B0147.Statements

open B0009.Statements B0089.Statements

/-- R0359 Extending the R0031 length-space lower bound to s < r for k = 1: for all integers
  k, r, n ≥ 1 and s ≥ 0, with t = k+1, C = 8·2^(3t)+18t+1, K = 14·C·2^(3t)·(2^(9t+1)+2),
  b = (1+k+k·2^(k+1))^(k-1)·s^k and F the (k+1)-bit XOR substitution of the pebbling formula of
  G(r, n) from R0204, (i) if b < r then every semantic R(k) refutation of F in formula space at
  most s with d axiom downloads and length ℓ satisfies rn(n+1) ≤ (4b+1)d and d ≤ ℓ, and (ii) if
  C ≤ s ≤ n then resolution with weakening refutes F in formula space at most s and length at
  most K·rn²/s -/
def LengthBelowSpace : Prop :=
  ∀ k r n s : Nat, 0 < k → 0 < r → 0 < n →
    let t := k + 1
    let C := 8 * 2 ^ (3 * t) + 18 * t + 1
    let K := 14 * C * 2 ^ (3 * t) * (2 ^ (9 * t + 1) + 2)
    let b := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
    (b < r → ∀ d l, Refutes (substitutedPebblingFormula k r n) k s Semantic d l →
      r * n * (n + 1) ≤ (4 * b + 1) * d ∧ d ≤ l) ∧
    (C ≤ s → s ≤ n → ∃ d l,
      Refutes (substitutedPebblingFormula k r n) 1 s Syntax d l ∧ s * l ≤ K * (r * n * n))

end B0147.Statements
