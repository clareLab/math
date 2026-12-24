module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0080

open Filter Topology

def HasPropertyT (G : Type) [Group G] : Prop :=
  ∃ (Q : Finset G) (κ : ℝ), 0 < κ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η

def IsResidualChain {G : Type*} [Group G] (c : ℕ → Subgroup G) : Prop :=
  (∀ j, (c j).Normal) ∧ (∀ j, (c j).FiniteIndex) ∧ Antitone c ∧ ⨅ j, c j = ⊥

open Classical in
noncomputable def permutationImage {k G I J : Type*} [CommRing k] [Group G]
    (A : Matrix I J (MonoidAlgebra k G)) (N : Subgroup G) :
    Matrix (I × (G ⧸ N)) (J × (G ⧸ N)) k :=
  Matrix.of fun x y => (A x.1 y.1).coeff.sum fun g c => if g • y.2 = x.2 then c else 0

noncomputable def normalizedRank {k G I J : Type*} [Field k] [Group G]
    (A : Matrix I J (MonoidAlgebra k G)) (N : Subgroup G) : ℝ :=
  (Module.finrank k (Submodule.span k (Set.range (permutationImage A N).transpose)) : ℝ) /
    N.index

open Classical in
noncomputable def cayleyAdjacency (k : Type*) [CommRing k] {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) (S : Finset Γ) : Matrix (Γ ⧸ N) (Γ ⧸ N) k :=
  Matrix.of fun x y => ((S.filter fun s => s • y = x).card : k)

noncomputable def normalizedAdjacencyRank (k : Type*) [Field k] {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) (S : Finset Γ) : ℝ :=
  (Module.finrank k (Submodule.span k (Set.range (cayleyAdjacency k N S).transpose)) : ℝ) /
    N.index

def wordBall {Γ : Type*} [Group Γ] (S : Finset Γ) (r : ℕ) : Set Γ :=
  {g | ∃ l : List Γ, l.length ≤ r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

namespace Statements

/-- R0179 Embedding into Kazhdan groups extending every normal p-power chain: for every prime p,
  every finitely generated group F embeds in a finitely generated group G with Kazhdan's property
  (T) such that every descending chain (F_j) of normal subgroups of F of p-power index with trivial
  intersection is (F ∩ G_j) for a descending chain (G_j) of normal subgroups of G of p-power index
  with trivial intersection and ⋂_j F·G_j = F -/
def KazhdanEmbedding : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] [Group.FG F],
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range

/-- R0180 Mod p ranks of a matrix over a Kazhdan group depend on the chain: for every prime p there
  are a finitely generated group G with Kazhdan's property (T), a matrix A over F_p[G] with b
  columns and descending chains (G_j), (G′_j) of normal subgroups of G of p-power index with
  trivial intersection such that, r_N denoting the F_p-rank of A over F_p[G/N] divided by [G : N],
  r_{G_j} → b, while r_{G′_j} ≤ b − 1 for every j and (r_{G′_j}) converges -/
def RankDependsOnChain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (a b : ℕ)
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G)) (c c' : ℕ → Subgroup G),
    Group.FG G ∧ HasPropertyT G ∧ IsResidualChain c ∧ IsResidualChain c' ∧
    (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
    Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 (b : ℝ)) ∧
    (∀ j, normalizedRank A (c' j) ≤ (b : ℝ) - 1) ∧
    ∃ L : ℝ, Tendsto (fun j => normalizedRank A (c' j)) atTop (𝓝 L)

/-- R0181 Mod p adjacency ranks of Cayley graphs of a Kazhdan group depend on the chain: for every
  odd prime p there are a group Γ with Kazhdan's property (T), a finite nonempty symmetric
  generating set S of Γ with 1 ∉ S, a real L and descending chains (N_j), (N′_j) of normal subgroups
  of finite index of Γ with trivial intersection, all contained in N′_0 with index a power of p in
  N′_0, such that S ∪ {1} maps injectively to Γ/N_j and to Γ/N′_j for every j, for every r both
  quotient maps are injective on the ball of radius r of the word metric of S for all large j,
  rk_{F_p} Adj Cay(Γ/N_j, S)/[Γ : N_j] → L and rk_{F_p} Adj Cay(Γ/N′_j, S)/[Γ : N′_j] ≤ L − 1/|S|
  for every j -/
def CayleyRankDependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ) (N N' : ℕ → Subgroup Γ) (L : ℝ),
      HasPropertyT Γ ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Γ) ∉ S ∧
      S.Nonempty ∧ IsResidualChain N ∧ IsResidualChain N' ∧ (∀ j, N j ≤ N' 0) ∧
      (∀ j, ∃ e, (N j).relIndex (N' 0) = p ^ e) ∧ (∀ j, ∃ e, (N' j).relIndex (N' 0) = p ^ e) ∧
      (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (insert 1 (S : Set Γ))) ∧
      (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (insert 1 (S : Set Γ))) ∧
      (∀ r, ∀ᶠ j in atTop, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (wordBall S r) ∧
        Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (wordBall S r)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L) ∧
      ∀ j, normalizedAdjacencyRank (ZMod p) (N' j) S ≤ L - 1 / (S.card : ℝ)

end Statements

end B0080
