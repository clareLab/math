module

public import B0205.Statements.Main

@[expose] public noncomputable section

namespace B0205.GroupRing

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v w

namespace Statements

open B0194

def TwistedApproximation : Prop :=
  ∀ (G I : Type u) (E : Type v) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I), P.Growing l →
    ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    ∀ (s : SylvesterRank (MonoidAlgebra E G)) (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
      Tendsto (fun i => permutationTwistRank s (P.π i) A) l (𝓝 (rowRank (A.map φ) : ℝ))

def PGroupTwistDomination : Prop :=
  ∀ (G : Type u) (E : Type v) (Q : Type w) [Group G] [DivisionRing E] [Group Q] [Fintype Q]
    (p : ℕ) [Fact p.Prime] [CharP E p], IsPGroup p Q →
    ∀ (π : G →* Q) (s : SylvesterRank (MonoidAlgebra E G)) (m n : ℕ)
      (A : Mat (MonoidAlgebra E G) m n), s.rank A ≤ permutationTwistRank s π A

def GreatestSylvesterRank : Prop :=
  ∀ (G I : Type u) (E : Type v) [Group G] [DivisionRing E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    (∀ᶠ i in l, IsPGroup p (P.Q i)) →
    ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    ∀ (s : SylvesterRank (MonoidAlgebra E G)) (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
      s.rank A ≤ rowRank (A.map φ)

def QuotientAndIdempotentRanks : Prop :=
  ∀ (G I : Type u) (E : Type v) [Group G] [DivisionRing E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    (∀ᶠ i in l, IsPGroup p (P.Q i)) →
    ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    (∀ (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (m n : ℕ)
        (A : Mat (MonoidAlgebra E G) m n),
        regularRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' N))) ≤
          rowRank (A.map φ)) ∧
    ∀ (s : SylvesterRank (MonoidAlgebra E G)) (n : ℕ) (e : Mat (MonoidAlgebra E G) n n),
      e * e = e → s.rank e = rowRank (e.map φ)

end Statements

end B0205.GroupRing
