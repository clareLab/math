module

public import B0080.Statements.Main

@[expose] public section

namespace B0146

open Filter Topology B0080

namespace Statements

/-- R0357 Mod 2 adjacency ranks of Cayley graphs of a Kazhdan group depend on the chain, R0181 at p
  = 2: there are a group Γ with Kazhdan's property (T), a finite nonempty symmetric generating set S
  with 1 ∉ S, reals L, L′ and descending chains (N_j), (N′_j) of normal subgroups of Γ of index a
  power of 2 with trivial intersection, N_j ≤ N′_j for every j, such that S ∪ {1} maps injectively
  to Γ/N_j and Γ/N′_j for every j, for every r both quotient maps are injective on the word ball
  B_S(r) for all large j, rk_{F_2} Adj Cay(Γ/N_j, S)/[Γ : N_j] → L, rk_{F_2} Adj Cay(Γ/N′_j, S)/[Γ :
  N′_j] → L′ and rk_{F_2} Adj Cay(Γ/N′_j, S)/[Γ : N′_j] ≤ L − 2/|S| for every j -/
def CayleyRankDependenceTwo : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ) (N N' : ℕ → Subgroup Γ) (L L' : ℝ),
    HasPropertyT Γ ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Γ) ∉ S ∧
    S.Nonempty ∧ IsResidualChain N ∧ IsResidualChain N' ∧ (∀ j, N j ≤ N' j) ∧
    (∀ j, ∃ e, (N j).index = 2 ^ e) ∧ (∀ j, ∃ e, (N' j).index = 2 ^ e) ∧
    (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (insert 1 (S : Set Γ))) ∧
    (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (insert 1 (S : Set Γ))) ∧
    (∀ r, ∀ᶠ j in atTop, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (wordBall S r) ∧
      Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (wordBall S r)) ∧
    Tendsto (fun j => normalizedAdjacencyRank (ZMod 2) (N j) S) atTop (𝓝 L) ∧
    Tendsto (fun j => normalizedAdjacencyRank (ZMod 2) (N' j) S) atTop (𝓝 L') ∧
    ∀ j, normalizedAdjacencyRank (ZMod 2) (N' j) S ≤ L - 2 / (S.card : ℝ)

/-- R0358 The Kazhdan group of R0179 and R0323 cannot in general be fixed for all primes: for every
  nontrivial group F with, for infinitely many primes p, a descending chain of normal subgroups of
  p-power index with trivial intersection, there is no finitely generated group G with Kazhdan's
  property (T) such that for every prime p and every such chain (F_j) in F there are a homomorphism
  ι : F → G and normal subgroups G_j of G of p-power index with ι⁻¹(G_j) = F_j for every j -/
def NoPrimeUniformKazhdanExtension : Prop :=
  ∀ (F : Type) [Group F], Nontrivial F →
    {p : ℕ | p.Prime ∧
      ∃ c : ℕ → Subgroup F, IsResidualChain c ∧ ∀ j, ∃ e, (c j).index = p ^ e}.Infinite →
    ¬ ∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧
      ∀ p : ℕ, p.Prime → ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ (ι : F →* G) (c' : ℕ → Subgroup G), (∀ j, (c' j).Normal) ∧
          (∀ j, ∃ e, (c' j).index = p ^ e) ∧ ∀ j, (c' j).comap ι = c j

end Statements

end B0146
