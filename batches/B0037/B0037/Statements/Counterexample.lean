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
  along a hyperfinite sequence of modules: for every finite field K and R = K × Λ with Λ the
  12-arrow Kronecker algebra over K, there are a von Neumann regular K-algebra S with a faithful
  Sylvester rank function r, an increasing sequence of finite-dimensional K-subspaces W_n of S with
  1 ∈ W_0 and union S such that dim(W_n + aW_n)/dim W_n → 1 for every a in S, and a K-algebra
  homomorphism ρ : R → S such that no hyperfinite sequence N_n of nonzero finite-dimensional
  R-modules has rk_{N_n}(A) → r(ρ(A)) as n → ∞ for every matrix A over R, where rk_N(A) =
  dim(AN^l)/dim N for a k × l matrix A -/
def AmenableRankAlgebraCounterexample : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K],
    ∃ (S : RankAlgebra.{u} K) (ρ : (K × ↥(kronecker K 12)) →ₐ[K] S.carrier),
      ExhaustiveFolner K S.carrier ∧
      ∀ N : ℕ → FinMod.{u, u, w} K (K × ↥(kronecker K 12)),
        (∀ n, 0 < (N n).dim) → Hyperfinite (Set.range N) →
        ¬ ∀ A : Mat (K × ↥(kronecker K 12)),
          Tendsto (fun n => normRank (N n) A) atTop (𝓝 (S.rank (A.map ρ)))

end B0037.Statements
