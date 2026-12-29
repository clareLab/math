module

public import B0017.Statements.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0145.Statements

open B0017.Statements

universe u

abbrev Cube4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

abbrev Bits4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

def GF2Linearizable4 {I E : Type} [AddCommGroup E] (H : I → AddSubgroup (Cube4 × E)) : Prop :=
  ∃ (_ : Module (ZMod 2) ((Bits4 × Bits4) × E)) (f : Cube4 × E ≃ (Bits4 × Bits4) × E)
    (U : I → Submodule (ZMod 2) ((Bits4 × Bits4) × E)), ∀ i x, f x ∈ U i ↔ x ∈ H i


/-- R0355 Profiles of up to seven subgroups of (Z/4)^4 × E are GF(2)/GF(7) mixtures, six subgroups
  are F_2-subspaces under one bijection, and eight can leave the closed cone of linear rank
  functions: for every abelian group E with 2E = 0, (i) for subgroups H_i, i ∈ I, of (Z/4)^4 × E
  with |I| ≤ 6 some bijection f : (Z/4)^4 × E → F_2^8 × E and subspaces U_i of the F_2-vector space
  F_2^8 × E have f(H_i) = U_i for every i; (ii) if E is finite, R0052 (i) and (ii) hold with (Z/4)^4
  in place of (Z/4)^3 -/
def FourFactorThresholds : Prop :=
  ∀ (E : Type) [AddCommGroup E], (∀ t : E, t + t = 0) →
    (∀ (I : Type) [Fintype I], Fintype.card I ≤ 6 →
        ∀ H : I → AddSubgroup (Cube4 × E), GF2Linearizable4 H) ∧
    (Finite E →
      (∀ n ≤ 7, ∀ H : Fin n → AddSubgroup (Cube4 × E), IsMixedRepresentable (logIndex 2 H)) ∧
      ∃ H : Fin 8 → AddSubgroup (Cube4 × E), logIndex 2 H ∉ closedCone IsRankFunction)

/-- R0356 An explicit δ = 2^(−2^((128/ε)^8)) in R0087: for every ε > 0, every field k, every n and
  all n × n matrices A and B over k with rank(AB − BA) < 2^(−2^((128/ε)^8))·n there are commuting n
  × n matrices A′ and B′ over k with rank(A − A′) < εn and rank(B − B′) < εn, A′ invertible if A is
  and B′ invertible if B is -/
def ExplicitModulus : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ (k : Type u) [Field k] (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')

end B0145.Statements
