module

public import B0194.Statements.Main
public import B0194.Rank.Reindex
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Units

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology

universe u v w

section GroupRing

open MonoidAlgebra
open scoped Classical

variable {G E Q : Type*} [Group G] [DivisionRing E] [Group Q] {m n : ℕ}

def permutationTwist (π : G →* Q) (A : B0194.Mat (MonoidAlgebra E G) m n) :
    Matrix (Fin m × Q) (Fin n × Q) (MonoidAlgebra E G) :=
  fun p r => (A p.1 r.1).coeff.sum fun g c => if π g * r.2 = p.2 then single g c else 0

def permutationTwistRank [Fintype Q] (s : B0194.SylvesterRank (MonoidAlgebra E G))
    (π : G →* Q) (A : B0194.Mat (MonoidAlgebra E G) m n) : ℝ :=
  s.rankOf (permutationTwist π A) / Fintype.card Q

end GroupRing

section CrossedProduct

structure CrossedProduct (E : Type u) (G : Type v) (R : Type w)
    [DivisionRing E] [Group G] [Ring R] where
  ι : E →+* R
  u : G → Rˣ
  u_one : u 1 = 1
  repr_unique : ∀ x : R, ∃! c : G →₀ E, x = c.sum fun g a => ι a * (u g : R)
  conj_mem : ∀ (g : G) (a : E), ∃ b : E, (u g : R) * ι a * ↑(u g)⁻¹ = ι b
  cocycle_mem : ∀ g h : G, ∃ c : E, (u g : R) * u h * ↑(u (g * h))⁻¹ = ι c

variable {E : Type u} {G : Type v} {R : Type w} [DivisionRing E] [Group G] [Ring R]

def CrossedProduct.coeff (C : CrossedProduct E G R) (x : R) : G →₀ E :=
  (C.repr_unique x).exists.choose

open scoped Classical in
def CrossedProduct.twistMatrix (C : CrossedProduct E G R) {X : Type*}
    (ρ : G →* Equiv.Perm X) {m n : ℕ} (A : Mat R m n) : Matrix (Fin m × X) (Fin n × X) R :=
  fun p q => (C.coeff (A p.1 q.1)).sum fun g a => if ρ g q.2 = p.2 then C.ι a * C.u g else 0

def leftAction {Q : Type*} [Group Q] (π : G →* Q) : G →* Equiv.Perm Q :=
  (MulAction.toPermHom Q Q).comp π

def IsHughesFreeCP (C : CrossedProduct E G R) (D : Type*) [DivisionRing D] (φ : R →+* D) :
    Prop :=
  Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
    ∀ H : Subgroup G, H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
      ∀ t : H, χ t = Multiplicative.ofAdd 1 → ∀ (s : Finset ℤ) (c : ℤ → D),
        (∀ z ∈ s, c z ∈ Subfield.closure
          (φ '' {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g})) →
        ∑ z ∈ s, c z * φ (C.u t) ^ z = 0 → ∀ z ∈ s, c z = 0

end CrossedProduct

section Permutation

open scoped Classical

def permArray {E G X : Type*} [DivisionRing E] [Group G] [MulAction G X] {m n : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) : Matrix (Fin m × X) (Fin n × X) E :=
  fun p q => (A p.1 q.1).coeff.sum fun g a => if g • q.2 = p.2 then a else 0

def permRank {E G : Type*} (X : Type*) [DivisionRing E] [Group G] [MulAction G X] [Fintype X]
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) : ℝ :=
  (rowRank (permArray (X := X) A) : ℝ) / Fintype.card X

def StabilizerGrowth (G : Type*) {I : Type*} [Group G] (X : I → Type*)
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] (l : Filter I) : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∀ a : ℕ, ∀ᶠ i in l,
    ∃ (K : Subgroup H) (Y : Finset (X i)), commutator H ≤ K ∧ a ≤ K.index ∧
      (∀ h : H, ∀ y ∈ Y, (h : G) • y ∈ Y) ∧ (∀ y ∈ Y, ∀ h : H, (h : G) • y = y → h ∈ K) ∧
      a * (Fintype.card (X i) - Y.card) ≤ Fintype.card (X i)

def orbitCount {G : Type*} [Group G] (X : Type*) [MulAction G X] (g : G) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) X)

def fixedCount {G : Type*} [Group G] (X : Type*) [MulAction G X] [Fintype X] (g : G) : ℕ :=
  (Finset.univ.filter fun x : X => g • x = x).card

def minusOne {E G : Type*} [DivisionRing E] [Group G] (g : G) : Mat (MonoidAlgebra E G) 1 1 :=
  Matrix.of fun _ _ => MonoidAlgebra.single g 1 - 1

end Permutation

namespace Statements

universe x

open scoped Classical

/-- R0558 Twisted approximation for every Sylvester matrix rank on crossed products: let πᵢ :
  G → Qᵢ be homomorphisms to finite groups along a proper filter on I such that |(πᵢ(H))^ab|
  → ∞ for every nontrivial finitely generated subgroup H of G, and let R = E ∗ G be a crossed
  product of a division ring E by G with homogeneous units u_g of degree g and u_1 = 1. Take G, I,
  the Qᵢ, E, R and the Hughes-free division rings in the next sentence in one universe. Then G
  is locally indicable, any two Hughes-free division rings of R are uniquely isomorphic over R,
  R has a Hughes-free division ring if it has a Sylvester matrix rank, and for every Sylvester
  matrix rank s on R, every Hughes-free division ring D of R and every m × n matrix A = Σ_g
  A_g u_g over R with A_g over E, s(Σ_g A_g u_g ⊗ P_{πᵢ(g)})/|Qᵢ| converges to rk_D(A),
  where P_q is the permutation matrix of left multiplication by q on Qᵢ. For the group ring R =
  E[G] this convergence holds with E and D in arbitrary universes. For every locally indicable
  group G, crossed product R = E ∗ G with a Hughes-free division ring D and finite G-set X,
  all in one universe, rk_D(Σ_g A_g u_g ⊗ P_g) = |X| rk_D(A) for every m × n matrix A =
  Σ_g A_g u_g over R with A_g over E, where P_g is the permutation matrix of g on X. This
  extends the convergence in R0529 and the twisted rank formula in R0530 for finite G-sets -/
def TwistedRankApproximation : Prop :=
  (∀ (G E R I : Type u) [Group G] [DivisionRing E] [Ring R] (C : CrossedProduct E G R)
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    LocallyIndicable G ∧
    (∀ (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] (φ₁ : R →+* D₁) (φ₂ : R →+* D₂),
      IsHughesFreeCP C D₁ φ₁ → IsHughesFreeCP C D₂ φ₂ →
        ∃! f : D₁ ≃+* D₂, f.toRingHom.comp φ₁ = φ₂) ∧
    (Nonempty (SylvesterRank R) →
      ∃ (D : Type u) (_ : DivisionRing D) (φ : R →+* D), IsHughesFreeCP C D φ) ∧
    ∀ (s : SylvesterRank R) (D : Type u) [DivisionRing D] (φ : R →+* D), IsHughesFreeCP C D φ →
      ∀ (m n : ℕ) (A : Mat R m n),
        Tendsto (fun i => s.rankOf (C.twistMatrix (leftAction (P.π i)) A) /
          Fintype.card (P.Q i)) l (𝓝 (rowRank (A.map φ) : ℝ))) ∧
  (∀ (G I : Type u) (E : Type v) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I), P.Growing l →
    ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    ∀ (s : SylvesterRank (MonoidAlgebra E G)) (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
      Tendsto (fun i => permutationTwistRank s (P.π i) A) l (𝓝 (rowRank (A.map φ) : ℝ))) ∧
  ∀ (G E R D X : Type u) [Group G] [DivisionRing E] [Ring R] [DivisionRing D] [Fintype X]
    (C : CrossedProduct E G R) (φ : R →+* D), LocallyIndicable G → IsHughesFreeCP C D φ →
    ∀ (ρ : G →* Equiv.Perm X) (m n : ℕ) (A : Mat R m n),
      rowRank ((C.twistMatrix ρ A).map φ) = Fintype.card X * rowRank (A.map φ)

/-- R0559 Greatest Sylvester matrix rank in characteristic p: let πᵢ : G → Qᵢ be
  homomorphisms to finite groups along a proper filter on I such that |(πᵢ(H))^ab| → ∞
  for every nontrivial finitely generated subgroup H of G, let p be a prime such that πᵢ(G)
  is a p-group for almost every i, and let R = E ∗ G be a crossed product of a division ring
  E of characteristic p by G with a Hughes-free division ring D, where G, I, the Qᵢ, E, R and
  D lie in one universe. Then s(A) ≤ rk_D(A) for every Sylvester matrix rank s on R and every
  matrix A over R, and rk_L(A) ≤ rk_D(A) for every homomorphism from R to a division ring L
  in any universe and every matrix A over R, so D is a universal division ring of fractions of
  R. For R = E[G] with E and D in arbitrary universes and Qᵢ a p-group for almost every i,
  the same two inequalities hold, s(e) = rk_D(e) for every Sylvester matrix rank s on E[G] and
  every idempotent matrix e over E[G], and for every finite-index normal subgroup N of G and
  every m × n matrix A over E[G] the rank over E of the induced right E-linear map E[G/N]ⁿ
  → E[G/N]ᵐ, divided by [G : N], is at most rk_D(A) -/
def GreatestSylvesterMatrixRank : Prop :=
  (∀ (G E R I : Type u) [Group G] [DivisionRing E] [Ring R] (C : CrossedProduct E G R)
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    ∀ (p : ℕ) [Fact p.Prime] [CharP E p], (∀ᶠ i in l, IsPGroup p (P.π i).range) →
    ∀ (D : Type u) [DivisionRing D] (φ : R →+* D), IsHughesFreeCP C D φ →
      (∀ (s : SylvesterRank R) (m n : ℕ) (A : Mat R m n), s.rank A ≤ rowRank (A.map φ)) ∧
      ∀ (L : Type x) [DivisionRing L] (θ : R →+* L) (m n : ℕ) (A : Mat R m n),
        rowRank (A.map θ) ≤ rowRank (A.map φ)) ∧
  ∀ (G I : Type u) (E : Type v) [Group G] [DivisionRing E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    (∀ᶠ i in l, IsPGroup p (P.Q i)) →
    ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    (∀ (s : SylvesterRank (MonoidAlgebra E G)) (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
      s.rank A ≤ rowRank (A.map φ)) ∧
    (∀ (L : Type x) [DivisionRing L] (θ : MonoidAlgebra E G →+* L) (m n : ℕ)
      (A : Mat (MonoidAlgebra E G) m n), rowRank (A.map θ) ≤ rowRank (A.map φ)) ∧
    (∀ (s : SylvesterRank (MonoidAlgebra E G)) (n : ℕ) (e : Mat (MonoidAlgebra E G) n n),
      e * e = e → s.rank e = rowRank (e.map φ)) ∧
    ∀ (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (m n : ℕ)
      (A : Mat (MonoidAlgebra E G) m n),
      regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' N))) ≤ rowRank (A.map φ)

/-- R0560 Permutation ranks on finite G-sets converge to the Hughes-free rank: let G be a group,
  l a filter on I and X_i finite G-sets, with G, I, the X_i and the coefficient division rings
  E in one universe. Write (∗) for the condition that for every nontrivial finitely generated
  subgroup H ≤ G and every a ∈ ℕ, for l-almost every i there are a subgroup K ≤ H of
  finite index ≥ a containing [H, H] and an H-invariant set Y ⊆ X_i with Stab_H(y) ≤ K for
  all y ∈ Y and a(|X_i| − |Y|) ≤ |X_i|. For A = Σ_g A_g g over E[G] with A_g over E and
  X_i nonempty, put r_i(A) = rk_E(Σ_g A_g ⊗ P_{i,g})/|X_i|, where P_{i,g} is the permutation
  matrix of g on X_i. If (∗) holds, l is proper and every X_i is nonempty, then G is locally
  indicable, for every E the group ring E[G] has a Hughes-free division ring in the universe
  of G, unique there up to unique isomorphism over E[G], and r_i(A) converges to rk_D(A) for
  every E, every Hughes-free division ring D of E[G] in any universe and every matrix A over
  E[G]. If (∗) holds and every X_i is nonempty, then for every finite T ⊆ G, all m, n ∈
  ℕ and every ε > 0, for l-almost every i we have |r_i(A) − rk_D(A)| ≤ ε for every E,
  every Hughes-free division ring D of E[G] in any universe and every m × n matrix A over E[G]
  whose entries are supported in T. If G is locally indicable and all its finitely generated
  subgroups are separable, then (∗) holds whenever for each finite-index normal subgroup N
  of G the proportion of x ∈ X_i with Stab_G(x) ≤ N (taken as 0 when X_i is empty) tends
  to 1 along l. Under the same assumptions on G, (∗) holds for X_i = G/V_i with finite-index
  subgroups V_i ≤ G such that for each finite-index normal subgroup N of G, V_i ≤ N for
  l-almost every i. This extends R0529 from the actions g · q = πᵢ(g)q on Qᵢ to families of
  nonempty finite G-sets satisfying (∗) -/
def PermutationRankApproximation : Prop :=
  (∀ (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot] (X : I → Type u)
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)],
    StabilizerGrowth G X l →
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type v) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => permRank (X i) A) l (𝓝 (rowRank (A.map φ) : ℝ))) ∧
  (∀ (G I : Type u) [Group G] (l : Filter I) (X : I → Type u)
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)],
    StabilizerGrowth G X l → ∀ (T : Finset G) (m n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
      ∀ (E : Type u) (D : Type v) [DivisionRing E] [DivisionRing D]
        (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ A : Mat (MonoidAlgebra E G) m n, (∀ j k, (A j k).coeff.support ⊆ T) →
          |permRank (X i) A - rowRank (A.map φ)| ≤ ε) ∧
  (∀ (G I : Type u) [Group G] (l : Filter I) (X : I → Type u) [∀ i, MulAction G (X i)]
    [∀ i, Fintype (X i)], LocallyIndicable G →
    (∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) →
    (∀ N : Subgroup G, N.Normal → N.FiniteIndex →
      Tendsto (fun i => ((Finset.univ.filter fun x : X i =>
        MulAction.stabilizer G x ≤ N).card : ℝ) / Fintype.card (X i)) l (𝓝 1)) →
    StabilizerGrowth G X l) ∧
  ∀ (G I : Type u) [Group G] (l : Filter I) (V : I → Subgroup G) [∀ i, (V i).FiniteIndex],
    LocallyIndicable G → (∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) →
    (∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∀ᶠ i in l, V i ≤ N) →
    @StabilizerGrowth G I _ (fun i => G ⧸ V i) (fun _ => inferInstance)
      (fun i => (V i).fintypeQuotientOfFiniteIndex) l

end Statements

end B0205
