module

public import B0113.UpperBound
public import B0113.Nonadaptive
public import B0113.ManyBatch
public import B0113.LeastCoordinates
public import B0113.Triangle

@[expose] public section

namespace B0113.Statements

theorem robust_query_cost : RobustQueryCost := by
  refine ⟨fun Ω _ _ h r q => ⟨B0113.nonadaptive_threshold h r q, ?_, ?_⟩, ?_⟩
  · intro t hc hrob
    exact B0113.adaptive_lower hc hrob
  · intro hcardΩ
    exact (B0113.adaptive_threshold (q := h + 2 * r + 1) hcardΩ).2 le_rfl
  · intro n hn
    exact B0113.triangleTree_spec hn

theorem two_batch_coordinates : TwoBatchCoordinates := by
  intro Ω _ _ h r
  refine ⟨B0113.two_batch_threshold h r, ?_⟩
  intro hp f hrob G V hwidth hdep
  exact B0113.two_batch_layout hp hrob G V hwidth hdep

theorem least_coordinates_for_batches : LeastCoordinatesForBatches := by
  intro R h r hR
  obtain ⟨n, g, hn, hg, hlow, hup⟩ := B0113.least_coordinates_of_upper hR fun g hg =>
    B0113.batch_upper hR hg
  obtain ⟨-, hM, hM1⟩ := B0113.exponent_real_bounds hR hg
  exact ⟨n, g, hn, hg, hM, hM1, hlow, hup⟩

theorem many_batch_coordinates : ManyBatchCoordinates := by
  intro h r t ht
  exact B0113.many_batch_upper ht

end B0113.Statements
