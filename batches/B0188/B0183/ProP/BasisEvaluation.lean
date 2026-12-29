module

public import B0183.ProP.QuotientEvaluation
public import B0183.ProP.QuotientRank

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

instance (U : OpenNormalSubgroup G) : Finite (GroupQuotient U) := finite_groupQuotient U

theorem IsProPGroup.isPGroup_quotient [T2Space G] {p : ℕ} [Fact p.Prime] (hG : IsProPGroup p G)
    (U : OpenNormalSubgroup G) : IsPGroup p (GroupQuotient U) := by
  obtain ⟨e, he⟩ := hG.index U
  exact IsPGroup.of_card (n := e) (by rw [← Subgroup.index_eq_card, he])

variable {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] {p : ℕ} [Fact p.Prime]
  (hp : (p : R) ∈ I) [T2Space G] (hG : IsProPGroup p G) {X : Type w} (b : FreeProPBasis p G X)

def quotientFamily (U : OpenNormalSubgroup G) :
    Series.NilpotentFamily I (MonoidAlgebra R (GroupQuotient U)) X :=
  groupFamily I p hp (hG.isPGroup_quotient U) (fun x => QuotientGroup.mk (b.generators x))
    (b.converges U).toFinset (fun x hx => by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hx
      exact (QuotientGroup.eq_one_iff _).mpr hx)

def quotientSeriesEval (U : OpenNormalSubgroup G) :
    Series R X →+* MonoidAlgebra R (GroupQuotient U) :=
  (quotientFamily I hp hG b U).eval

theorem quotientAlgebraMap_quotientSeriesEval {U V : OpenNormalSubgroup G} (h : U ≤ V)
    (f : Series R X) :
    quotientAlgebraMap R h (quotientSeriesEval I hp hG b U f) =
      quotientSeriesEval I hp hG b V f := by
  refine Series.NilpotentFamily.map_eval (quotientAlgebraMap R h) _ _ ?_ f
  funext x
  show single _ 1 - 1 = quotientAlgebraMap R h (single _ 1 - 1)
  rw [map_sub, map_one]
  simp [quotientAlgebraMap, quotientHom, MonoidAlgebra.mapDomain_single]
  rfl

def basisEvaluation : Series R X →+* completedGroupAlgebra G R :=
  (RingHom.pi fun U => quotientSeriesEval I hp hG b U).codRestrict
    (completedGroupAlgebra G R) fun f _ _ h => quotientAlgebraMap_quotientSeriesEval I hp hG b h f

theorem quotientEvaluation_basisEvaluation (U : OpenNormalSubgroup G) (f : Series R X) :
    quotientEvaluation R U (basisEvaluation I hp hG b f) = quotientSeriesEval I hp hG b U f :=
  rfl

theorem quotientSeriesEval_C (U : OpenNormalSubgroup G) (r : R) :
    quotientSeriesEval I hp hG b U (Series.C r) = algebraMap R _ r :=
  Series.NilpotentFamily.eval_C _ r

end B0183
