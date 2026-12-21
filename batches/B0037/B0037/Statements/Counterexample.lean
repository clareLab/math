module

public import B0037.Statements.Main

@[expose] public section

namespace B0037.Statements

open Module Filter Topology

universe u w

structure RankAlgebra (K : Type u) [Field K] where
  carrier : Type u
  [isRing : Ring carrier]
  [isAlgebra : Algebra K carrier]
  rank : Mat carrier → ℝ
  isSylvester : IsSylvester rank
  faithful : ∀ A : Mat carrier, rank A = 0 → A.2.2 = 0
  regular : ∀ a : carrier, ∃ b : carrier, a * b * a = a

attribute [instance] RankAlgebra.isRing RankAlgebra.isAlgebra

def ExhaustiveFolner (K : Type u) (S : Type*) [Field K] [Ring S] [Algebra K S] : Prop :=
  ∃ W : ℕ → Submodule K S, (∀ n, FiniteDimensional K (W n)) ∧ Monotone W ∧ (1 : S) ∈ W 0 ∧
    (∀ a : S, ∃ n, a ∈ W n) ∧
    ∀ a : S, Tendsto (fun n => (finrank K ↥(W n ⊔ (W n).map (LinearMap.mulLeft K a)) : ℝ) /
      finrank K (W n)) atTop (𝓝 1)

/-- R0086 Over every finite field K, a rank algebra with an exhaustive Følner sequence whose rank
  function on the product of K with the 12-arrow Kronecker algebra is no limit of normalised ranks
  along a hyperfinite sequence of modules: for every finite field K let Λ be the K-algebra of the
  13 × 13 matrices [[a, 0], [x, cI]] with a and c in K, x in K^12 and I the 12 × 12 identity matrix
  (the 12-arrow Kronecker algebra), and let R = K × Λ; a module is a finite-dimensional left
  R-module on which K acts through R, dim is the dimension over K, submodules are over R, for a ring
  S a matrix over S is a k × l matrix over S with k, l ≥ 1 and a Sylvester rank function on S is a
  real function r on matrices over S with r(1) = 1 for the 1 × 1 identity matrix,
  r([[A, 0], [0, B]]) = r(A) + r(B), r([[A, 0], [C, B]]) ≥ r(A) + r(B), r(AB) ≤ r(A) and
  r(AB) ≤ r(B) for all matrices A, B and C over S of compatible sizes, the normalised rank rk_M(A)
  of a matrix A over R on a module M ≠ 0 is the dimension of the image of the map M^l → M^k,
  v ↦ (Σ_j A_ij v_j)_i, divided by dim M, and a sequence of modules is hyperfinite if for every
  η > 0 there is a natural number L such that every term M has submodules P_1, …, P_s, for some
  natural number s, whose sum is direct, each of dimension at most L, with
  dim(P_1 + … + P_s) ≥ (1 − η) dim M; then there are a rank algebra over K, that is a K-algebra S in
  which every y has some z with yzy = y together with a Sylvester rank function r on S such that
  r(A) = 0 only for zero matrices A, an exhaustive Følner sequence of S, that is finite-dimensional
  K-subspaces W_0 ⊆ W_1 ⊆ … of S with 1 in W_0 and union S such that dim(W_n + aW_n)/dim W_n → 1 for
  every a in S, where aW_n = {aw : w in W_n}, and a unital K-algebra homomorphism ρ : R → S such
  that no hyperfinite sequence N_n of nonzero modules has rk_{N_n}(A) → r(ρ(A)) as n → ∞ for every
  matrix A over R, with ρ applied entrywise -/
def AmenableRankAlgebraCounterexample : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K],
    ∃ (S : RankAlgebra.{u} K) (ρ : (K × ↥(kronecker K 12)) →ₐ[K] S.carrier),
      ExhaustiveFolner K S.carrier ∧
      ∀ N : ℕ → FinMod.{u, u, w} K (K × ↥(kronecker K 12)),
        (∀ n, 0 < (N n).dim) → Hyperfinite (Set.range N) →
        ¬ ∀ A : Mat (K × ↥(kronecker K 12)),
          Tendsto (fun n => normRank (N n) A) atTop (𝓝 (S.rank (A.map ρ)))

end B0037.Statements
