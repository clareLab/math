module

public import B0082.Graph.TreePoints

@[expose] public section

namespace B0082

theorem euclidean_cone_cat_zero (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : IsEdgeWeight G w)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c) :
    IsCATZero (euclideanConeDist (metricGraphDist G w)) :=
  isCATZero_euclideanConeDist (metricGraphDist G w) (metricGraphDist_self hw hG)
    (metricGraphDist_comm hw hG) (metricGraphDist_triangle hw hG) (exists_intermediate hw hG)
    fun _ _ _ _ hx hper => tripod_of_points hw hG hC hx hper

end B0082
