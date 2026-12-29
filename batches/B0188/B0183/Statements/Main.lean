module

public import B0183.Statements.Auxiliary
public import B0183.ProP.ScalarExtension
public import B0183.ProP.ResidualApproximation
public import B0183.ProP.CosetQuotient

@[expose] public section

noncomputable section

namespace B0183.Statements

open B0176 Filter IsLocalRing

universe u v w z

def PrincipalEmbedding : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (x : R), x ≠ 0 → ¬IsUnit x →
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
      (_ : IsLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O) (f : R →+* O),
      Function.Injective f ∧ f x ∈ maximalIdeal O ∧ maximalIdeal O ≠ ⊥

/-- R0471 Rank approximation for free pro-p groups: let p be prime, R a commutative Noetherian
  domain in which p is a nonunit, G a pro-p group with a convergent free basis and Λ the
  localization of R[[G]] at the nonzero scalars. For every matrix A over Λ there exist an embedding
  R → O into a complete local principal ideal domain of residue characteristic p and a clearing sA =
  B with 0 ≠ s ∈ R and B over R[[G]]. Along the net of all open normal subgroups U of G directed by
  reverse inclusion, the ranks over Frac(R) of A in the regular representation of G/U, divided by
  [G:U], converge to their supremum d ∈ ℕ. Then d = 0 exactly when A = 0, and d is at most the inner
  rank of A over Λ, with equality for inner rank at most one. For every such embedding and clearing,
  d is the inner rank of the image of B over O[[G]]. For any commutative Noetherian domain and any
  nonzero nonunit there is an embedding into a complete discrete valuation ring sending that element
  into its maximal ideal -/
def FreeApproximation : Prop :=
  PrincipalEmbedding.{u} ∧
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R],
    ¬IsUnit (p : R) → ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], IsProPGroup p G → ∀ (X : Type w), FreeProPBasis p G X →
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
        (∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
          (_ : IsLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O)
          (_ : CharP (ResidueField O) p) (f : R →+* O), Function.Injective f) ∧
        (∃ s : R, s ≠ 0 ∧ ∃ B : Mat (completedGroupAlgebra G R) a c,
          s • A = B.map (toLocalization G R)) ∧
        ∃ d : ℕ, QuotientRankLimit A d ∧ QuotientRankBound A d ∧ d ≤ innerRank A ∧
          IsLUB (Set.range (normalizedRank A)) (d : ℝ) ∧ (d = 0 ↔ A = 0) ∧
          (innerRank A ≤ 1 → d = innerRank A) ∧
          ∀ (O : Type z) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [IsLocalRing O]
            [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
            (f : R →+* O), Function.Injective f → ∀ s : R, s ≠ 0 →
            ∀ B : Mat (completedGroupAlgebra G R) a c, s • A = B.map (toLocalization G R) →
              d = innerRank (B.map (mapCoefficients G f))

open scoped Classical in
def AdicExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (I : Ideal R) [IsAdicComplete I R],
    (p : R) ∈ I → ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], IsProPGroup p G → ∀ (X : Type w) (b : FreeProPBasis p G X),
      ∃ e : completedGroupAlgebra G R ≃+* Series R X,
        (∀ s, e (algebraMap R _ s) = Series.C s) ∧
        ∀ x, e (groupElement R (b.generators x)) =
          1 + (⟨fun w => if w = [x] then 1 else 0⟩ : Series R X)

def PrincipalSylvester : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ (X : Type w), FreeProPBasis p G X →
      IsSylvesterDomain (completedGroupAlgebra G R)

/-- R0472 Magnus expansion and the limit in R0471: for every prime p, commutative ring R complete
  and separated for an ideal containing p and pro-p group G with convergent free basis (g_x) indexed
  by X, there is an R-algebra isomorphism R[[G]] → R⟨⟨X⟩⟩ sending g_x to 1 + x. For R a complete
  Noetherian local domain of residue characteristic p, there is such an isomorphism with the
  following property. Every matrix A over Λ admits a clearing sA = B as in R0471. For every such
  clearing, the inner rank of the expansion of B over Frac(R)⟨⟨X⟩⟩ is the maximum of its inner ranks
  on finite subalphabets as in R0450 and is both the limit and an upper bound in R0471. When R is
  principal, R[[G]] is a Sylvester domain and the inner rank of A over Λ and, for integral matrices,
  the inner rank over R[[G]] each give this limit and upper bound -/
def CompleteApproximation : Prop :=
  AdicExpansion.{u, v, w} ∧ MagnusApproximation.{u, v, w} ∧
    PrincipalFreeApproximation.{u, v, w} ∧ PrincipalSylvester.{u, v, w}

def RestrictionFormula : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (H : Subgroup G) [CompactSpace H],
    IsOpen (H : Set G) → ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
      ∃ B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index),
        ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
          integralRank A U = integralRank B (subgroupIntersection H U) / H.index

def IndexTransfer (L : ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {R : Type u} [CommRing R] [IsDomain R] {a c : ℕ},
    Mat (LocalizedGroupAlgebra G R) a c → ℝ → Prop) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (H : Subgroup G) [CompactSpace H],
    IsOpen (H : Set G) → ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
      (∀ B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index),
        ∃ d : ℕ, L (B.map (toLocalization H R)) d) → ∃ d : ℕ, L A ((d : ℝ) / H.index)

/-- R0473 Denominators for compact overgroups of free pro-p groups: let p be prime, R a commutative
  Noetherian local domain of residue characteristic p, G a compact Hausdorff group and H an open
  pro-p subgroup of G with a convergent free basis. For every matrix over the localization of R[[G]]
  at the nonzero scalars, the normalized regular ranks of R0471 converge under refinement of open
  normal subgroups U to d/[G:H] for some nonnegative integer d, and this limit bounds the ranks
  above for U ⊆ H. For every finite subgroup F of G the sum of its elements has normalized rank
  1/|F| whenever F projects injectively to G/U and hence eventually. Over any commutative domain and
  compact topological group this equality holds at every such quotient and eventually along every
  descending sequence of open normal subgroups with trivial intersection. For any commutative domain
  R, compact Hausdorff G and open H of index e, each a × c matrix over R[[G]] has an ae × ce matrix
  over R[[H]] whose normalized rank at each open normal subgroup U of G contained in H is e times
  that of the original at U. If all ae × ce matrices over R[[H]] have integral limits, all a × c
  matrices over the scalar localization for G have limits in (1/e)ℕ, both for nets and for limits
  common to all such sequences -/
def OpenSubgroupApproximation : Prop :=
  RestrictionFormula.{u, v} ∧ IndexTransfer.{u, v} (fun A d => RankLimit A d) ∧
  IndexTransfer.{u, v} (fun A d => QuotientRankLimit A d) ∧ AttainedDenominator.{u, v, z} ∧
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → IsProPGroup p H →
    ∀ (X : Type w), FreeProPBasis p H X →
      (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
        ∃ d : ℕ, QuotientRankLimit A ((d : ℝ) / H.index) ∧
          ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H → normalizedRank A U ≤ (d : ℝ) / H.index) ∧
      ∀ (F : Type z) [Group F] [Fintype F] (f : F →* G), Function.Injective f →
        (∀ U : OpenNormalSubgroup G,
          Function.Injective ((QuotientGroup.mk' U.toSubgroup).comp f) →
          normalizedRank (subgroupSum R f) U = 1 / (Fintype.card F : ℝ)) ∧
        ∀ᶠ U in atBot, normalizedRank (subgroupSum R f) U = 1 / (Fintype.card F : ℝ)

/-- R0474 Finite-dimensional approximation of inner rank in R0450: for every field k, set X and
  matrix A of inner rank r over k⟨⟨X⟩⟩, every unital ring homomorphism k⟨⟨X⟩⟩ → M_m(k) with m ∈ ℕ
  gives A block matrix rank at most mr. There is a finite J ⊆ X such that for every ε > 0 there are
  m > 0 and n ≥ 0 in ℕ and a unital k-algebra homomorphism to M_m(k) depending only on coefficients
  of words in J of length less than n that gives A rank greater than m(r − ε) -/
def SeriesApproximation : Prop :=
  ∀ (k : Type u) [Field k] (X : Type w) {a c : ℕ}
    (A : Mat (Series k X) a c),
    (∀ (m : ℕ) (ψ : Series k X →+* Mat k m m),
      (Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
        ψ (A i.1 j.1) i.2 j.2).rank ≤ innerRank A * m) ∧
    ∃ J : Finset X, ∀ ε : ℝ, 0 < ε →
    ∃ (m n : ℕ) (ψ : Series k X →+* Mat k m m), 0 < m ∧
      (∀ s, ψ (Series.C s) = s • 1) ∧
      (∀ f, (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0) ∧
      ((innerRank A : ℝ) - ε) * m <
        (Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
          ψ (A i.1 j.1) i.2 j.2).rank

def IntegralLimits (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d

def PositiveCharacteristicLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [CharP R p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
      Antitone (normalizedRank A) ∧ QuotientRankLimit A (⨆ U, normalizedRank A U)

/-- R0475 Transfer of rank approximation from fields: let p be prime and G a pro-p group. Suppose
  that for every field k of characteristic p and every matrix over k[[G]], the normalized regular
  ranks of R0471 converge to its inner rank along every descending sequence of open normal subgroups
  with trivial intersection. Then for every commutative Noetherian local domain R of residue
  characteristic p and every matrix over R[[G]] localized at the nonzero scalars, a nonnegative
  integer bounds all normalized regular ranks over Frac(R) and is their limit along every such
  sequence. For any compact topological group G and discrete valuation ring R the same conclusion
  holds assuming the inner rank formula just for the residue field. Unconditionally for pro-p G and
  any commutative domain R of characteristic p the normalized ranks of each scalar-localized matrix
  increase weakly under refinement and converge as a net to their supremum. For pro-p G, any
  commutative domain R, homomorphism R → k to a field of characteristic p, matrix over R[[G]] and
  open normal subgroups U ⊆ V of G, the normalized rank over k at V is at most that over Frac(R) at
  U -/
def ResidualTransfer : Prop :=
  PositiveCharacteristicLimit.{u, v} ∧ QuotientRankSpecialization.{u, v, w} ∧
  (∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], IsProPGroup p G →
    (∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k) →
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [CharP (ResidueField R) p], IntegralLimits G R) ∧
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R],
    maximalIdeal R ≠ ⊥ → HasIntegralApproximation G (ResidueField R) → IntegralLimits G R

end B0183.Statements
