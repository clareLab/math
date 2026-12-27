module

public import B0157.Classification

@[expose] public section

namespace B0157

open B0157.Statements

universe u

theorem kronecker_product_rank_classification : KroneckerProductRankClassification.{u} := by
  refine ⟨fun D K _ k d A hd hA a b ha0 ha1 hb0 hb1 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := rate_bound A hd hA ha0 ha1 hb0 hb1
    refine ⟨h1, h2.trans_eq ?_⟩
    unfold rateConstant
    ring
  · intro D m₀ hD K _ k d A hd hm
    classical
    exact half_sub_bernoulliAvg_kronProd_ge hD A hd hm

theorem upper_triangular_rank_deficit : UpperTriangularKroneckerRankDeficit.{u} := by
  intro K _ k a ha0 ha1
  exact upperTriangular_deficit k a ha0 ha1

end B0157
