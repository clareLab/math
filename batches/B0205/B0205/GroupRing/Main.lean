module

public import B0205.GroupRing.CyclicTwist
public import B0205.GroupRing.TriangularRank
public import B0194.Rank.RegularRankLimit
public import B0194.Rank.RankCongruence
public import B0194.Rank.InnerInverse

@[expose] public noncomputable section

namespace B0205.GroupRing

open Filter Topology Matrix MonoidAlgebra B0194
open scoped Classical

universe u v w

theorem greatest_sylvester_rank : Statements.GreatestSylvesterRank.{u, v, w} := by
  intro G I E _ _ p _ _ l _ P h hp D _ φ hφ s m n A
  have ht := twisted_approximation.{u, v, w} G I E l P h D φ hφ s m n A
  exact ge_of_tendsto ht (hp.mono fun i hi =>
    pGroup_twist_domination.{u, v, u} G E (P.Q i) p hi (P.π i) s m n A)

theorem divisionRank_le {G I : Type u} {E : Type v} [Group G] [DivisionRing E] (p : ℕ)
    [Fact p.Prime] [CharP E p] (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I)
    (h : P.Growing l) (hp : ∀ᶠ i in l, IsPGroup p (P.Q i)) {D : Type w} [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hφ : IsHughesFree E G D φ) {L : Type*} [DivisionRing L]
    (θ : MonoidAlgebra E G →+* L) {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    rowRank (A.map θ) ≤ rowRank (A.map φ) := by
  have hg := greatest_sylvester_rank.{u, v, w} G I E p l P h hp D φ hφ
    ((divisionRank L).comap θ) m n A
  rw [SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank] at hg
  exact_mod_cast hg

theorem quotient_and_idempotent_ranks : Statements.QuotientAndIdempotentRanks.{u, v, w} := by
  intro G I E _ _ p _ _ l _ P h hp D _ φ hφ
  have hg := greatest_sylvester_rank.{u, v, w} G I E p l P h hp D φ hφ
  refine ⟨fun N _ _ m n A => ?_, fun s n e he => ?_⟩
  · have hq := hg (finiteImageRank E (QuotientGroup.mk' N)) m n A
    rwa [finiteImageRank_eq] at hq
  · let t := (divisionRank D).comap φ
    have ht (a c : ℕ) (X : Mat (MonoidAlgebra E G) a c) : t.rank X = rowRank (X.map φ) := by
      rw [SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank]
    have hsum (r : SylvesterRank (MonoidAlgebra E G)) : r.rank e + r.rank (1 - e) = n := by
      refine le_antisymm ?_ ?_
      · exact r.rank_add_le_of_mul_zero e (1 - e)
          (by rw [Matrix.mul_sub, Matrix.mul_one, he, sub_self])
      · have h1 := r.rank_add_le e (1 - e)
        rwa [add_sub_cancel, r.rank_one_eq] at h1
    have h1 := hg s n n e
    have h2 := hg s n n (1 - e)
    have h3 := hsum s
    have h4 := hsum t
    rw [ht, ht] at h4
    linarith

end B0205.GroupRing
