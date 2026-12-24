module

public import B0082.Distortion.Sector
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0082

open Real SimpleGraph
open scoped NNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}

theorem coneDist_le_same_dart (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d : G.Dart) {r r' : ℝ≥0} (hr' : (r' : ℝ) ≤ 1) (s s' : unitInterval) :
    euclideanConeDist (metricGraphDist G w) (r, (d, s)) (r', (d, s')) ≤
      |(r : ℝ) - r'| + w d.fst d.snd * |(s : ℝ) - s'| := by
  have h0 := metricGraphDist_self hw hG
  have hs := metricGraphDist_comm hw hG
  have ht := metricGraphDist_triangle hw hG
  have t := euclideanConeDist_triangle (metricGraphDist G w) h0 hs ht (r, (d, s)) (r', (d, s))
    (r', (d, s'))
  rw [euclideanConeDist_same_ray _ h0] at t
  refine t.trans (add_le_add le_rfl ?_)
  set α := min π (metricGraphDist G w (d, s) (d, s'))
  have hα0 : 0 ≤ α := le_min Real.pi_pos.le (metricGraphDist_nonneg hw hG _ _)
  have hαδ : α ≤ metricGraphDist G w (d, s) (d, s') := min_le_right _ _
  have hr0 := NNReal.coe_nonneg r'
  have hcos := Real.one_sub_sq_div_two_le_cos (x := α)
  have hrad : (r' : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r' * r' * Real.cos α ≤ α ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr' hr0, sq_nonneg α]
  show √((r' : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r' * r' * Real.cos α) ≤ _
  calc √((r' : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r' * r' * Real.cos α) ≤ √(α ^ 2) :=
        Real.sqrt_le_sqrt hrad
    _ = α := Real.sqrt_sq hα0
    _ ≤ _ := hαδ.trans (metricGraphDist_le_same_dart d s s')

noncomputable def dartChart (d : G.Dart) (x : unitInterval × unitInterval) :
    {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} :=
  ⟨(⟨x.1, x.1.2.1⟩, (d, x.2)), by rw [← NNReal.coe_le_coe]; exact x.1.2.2⟩

theorem compactSpace_coneUnitBall (hw : IsEdgeWeight G w)
    (hG : G.Connected) [PseudoMetricSpace {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}]
    (hdist : ∀ a b : {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1},
      dist a b = euclideanConeDist (metricGraphDist G w) a.1 b.1) :
    CompactSpace {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} := by
  have hfin : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have hcont : ∀ d : G.Dart, Continuous (dartChart d) := by
    intro d
    refine (LipschitzWith.of_dist_le_mul (K := (1 + w d.fst d.snd).toNNReal)
      fun x y => ?_).continuous
    rw [hdist, Real.coe_toNNReal _ (by linarith [dartLength_pos hw d]), Prod.dist_eq,
      Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have h := coneDist_le_same_dart hw hG d (r := ⟨x.1, x.1.2.1⟩) (r' := ⟨y.1, y.1.2.1⟩)
      y.1.2.2 x.2 y.2
    have h1 := le_max_left |(x.1 : ℝ) - y.1| |(x.2 : ℝ) - y.2|
    have h2 := le_max_right |(x.1 : ℝ) - y.1| |(x.2 : ℝ) - y.2|
    have ha := dartLength_pos hw d
    refine h.trans ?_
    show |(x.1 : ℝ) - y.1| + w d.fst d.snd * |(x.2 : ℝ) - y.2| ≤ _
    nlinarith
  have hcov : (Set.univ : Set {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}) =
      ⋃ d : G.Dart, Set.range (dartChart d) := by
    ext ⟨⟨r, d, s⟩, hr⟩
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    have hr1 : (r : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hr
    exact ⟨d, (⟨r, r.2, hr1⟩, s), rfl⟩
  refine ⟨?_⟩
  rw [hcov]
  exact isCompact_iUnion fun d => isCompact_range (hcont d)

end B0082
