module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0019.Statements

universe u v

/-- R0055 Sparse matrices with nonzero diagonal have rank at least n²/s: for every field K,
  every finite index set I and every I × I matrix M over K with M i i ≠ 0 for every i, |I|² ≤
  rank(M)·s(M), where s(M) is the number of pairs (i, j) with M i j ≠ 0 -/
def SparseRankBound : Prop :=
  ∀ (K : Type u) [Field K] (I : Type v) [Fintype I] (M : Matrix I I K), (∀ i, M i i ≠ 0) →
    Fintype.card I ^ 2 ≤ M.rank * Nat.card {p : I × I // M p.1 p.2 ≠ 0}

end B0019.Statements
