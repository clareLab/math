module

public import B0082.Graph.SubdivisionIsometry

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem projectPoint_segmentPoint (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) (s : unitInterval) :
    projectPoint d₀ σ (segmentPoint d₀ hσ0 hσ1 s) = (d₀, s) := by
  have hne : d₀.snd ≠ d₀.fst := d₀.adj.ne.symm
  unfold segmentPoint
  split_ifs with h
  · simp only [projectPoint, subdivisionDartLeft, subdivisionProjection, ite_true]
    refine Prod.ext rfl (Subtype.ext ?_)
    show (σ : ℝ) * (s / σ) = s
    field_simp
  · simp only [projectPoint, subdivisionDartRight, subdivisionProjection, hne, ite_false]
    refine Prod.ext rfl (Subtype.ext ?_)
    show 1 - (1 - (σ : ℝ)) * (1 - (s - σ) / (1 - σ)) = s
    have : (1 : ℝ) - σ ≠ 0 := by linarith
    field_simp
    ring

theorem segmentPoint_lipschitz_of_le [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d₀ : G.Dart)
    {σ : unitInterval} (hσ0 : 0 < (σ : ℝ)) (hσ1 : (σ : ℝ) < 1) {s t : unitInterval}
    (hst : (s : ℝ) ≤ t) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (segmentPoint d₀ hσ0 hσ1 s) (segmentPoint d₀ hσ0 hσ1 t) ≤ w d₀.fst d₀.snd * (t - s) := by
  classical
  have hne : d₀.snd ≠ d₀.fst := d₀.adj.ne.symm
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  have h1σ : (0 : ℝ) < 1 - σ := by linarith
  unfold segmentPoint
  split_ifs with hs ht ht
  · refine (metricGraphDist_le_same_dart _ _ _).trans (le_of_eq ?_)
    show (if d₀.fst = d₀.fst then (σ : ℝ) * w d₀.fst d₀.snd else (1 - σ) * w d₀.fst d₀.snd) *
      |(s : ℝ) / σ - t / σ| = _
    rw [ite_eq_left rfl, show (s : ℝ) / σ - t / σ = -((t - s) / σ) by ring, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) hσ0.le)]
    field_simp
  · have e1 := metricGraphDist_le_same_dart (G := edgeSubdivision G d₀.fst d₀.snd)
      (w := edgeSubdivisionWeight w d₀.fst d₀.snd σ) (subdivisionDartLeft d₀)
      ⟨(s : ℝ) / σ, div_nonneg s.2.1 hσ0.le, (div_le_one hσ0).mpr hs⟩ 1
    have e3 := metricGraphDist_le_same_dart (G := edgeSubdivision G d₀.fst d₀.snd)
      (w := edgeSubdivisionWeight w d₀.fst d₀.snd σ) (subdivisionDartRight d₀) 0
      ⟨((t : ℝ) - σ) / (1 - σ), div_nonneg (by linarith) h1σ.le,
        (div_le_one h1σ).mpr (by linarith [t.2.2])⟩
    have e2 : metricGraphDist (edgeSubdivision G d₀.fst d₀.snd)
        (edgeSubdivisionWeight w d₀.fst d₀.snd σ) (subdivisionDartLeft d₀, 1)
        (subdivisionDartRight d₀, 0) = 0 := by
      have z1 := metricGraphDist_reversePoint_self hw' hG' (subdivisionDartLeft d₀, 1)
      rw [reversePoint, unitInterval.symm_one] at z1
      have z2 := metricGraphDist_vertex_eq_zero hw' hG'
        (d := (subdivisionDartLeft d₀).symm) (d' := subdivisionDartRight d₀) rfl
      have t1 := metricGraphDist_triangle hw' hG' (subdivisionDartLeft d₀, 1)
        ((subdivisionDartLeft d₀).symm, 0) (subdivisionDartRight d₀, 0)
      linarith [metricGraphDist_nonneg hw' hG' (subdivisionDartLeft d₀, 1)
        (subdivisionDartRight d₀, 0)]
    have t1 := metricGraphDist_triangle hw' hG' (subdivisionDartLeft d₀,
      ⟨(s : ℝ) / σ, div_nonneg s.2.1 hσ0.le, (div_le_one hσ0).mpr hs⟩)
      (subdivisionDartLeft d₀, 1) (subdivisionDartRight d₀, ⟨((t : ℝ) - σ) / (1 - σ),
        div_nonneg (by linarith) h1σ.le, (div_le_one h1σ).mpr (by linarith [t.2.2])⟩)
    have t2 := metricGraphDist_triangle hw' hG' (subdivisionDartLeft d₀, 1)
      (subdivisionDartRight d₀, 0) (subdivisionDartRight d₀, ⟨((t : ℝ) - σ) / (1 - σ),
        div_nonneg (by linarith) h1σ.le, (div_le_one h1σ).mpr (by linarith [t.2.2])⟩)
    have w1 : edgeSubdivisionWeight w d₀.fst d₀.snd σ (subdivisionDartLeft d₀).fst
        (subdivisionDartLeft d₀).snd = σ * w d₀.fst d₀.snd := ite_eq_left rfl
    have w3 : edgeSubdivisionWeight w d₀.fst d₀.snd σ (subdivisionDartRight d₀).fst
        (subdivisionDartRight d₀).snd = (1 - σ) * w d₀.fst d₀.snd := ite_eq_right hne
    rw [w1] at e1
    rw [w3] at e3
    have c1 : (σ : ℝ) * w d₀.fst d₀.snd * |(s : ℝ) / σ - ((1 : unitInterval) : ℝ)| =
        w d₀.fst d₀.snd * (σ - s) := by
      rw [Set.Icc.coe_one, abs_of_nonpos (by rw [sub_nonpos, div_le_one hσ0]; exact hs)]
      field_simp
      ring
    have c3 : (1 - σ) * w d₀.fst d₀.snd * |((0 : unitInterval) : ℝ) - (t - σ) / (1 - σ)| =
        w d₀.fst d₀.snd * (t - σ) := by
      rw [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h1σ.le)]
      field_simp
    have c1' : metricGraphDist (edgeSubdivision G d₀.fst d₀.snd)
        (edgeSubdivisionWeight w d₀.fst d₀.snd σ) (subdivisionDartLeft d₀,
          ⟨(s : ℝ) / σ, div_nonneg s.2.1 hσ0.le, (div_le_one hσ0).mpr hs⟩)
        (subdivisionDartLeft d₀, 1) ≤ w d₀.fst d₀.snd * (σ - s) := by
      exact e1.trans (le_of_eq c1)
    have c3' : metricGraphDist (edgeSubdivision G d₀.fst d₀.snd)
        (edgeSubdivisionWeight w d₀.fst d₀.snd σ) (subdivisionDartRight d₀, 0)
        (subdivisionDartRight d₀, ⟨((t : ℝ) - σ) / (1 - σ), div_nonneg (by linarith) h1σ.le,
          (div_le_one h1σ).mpr (by linarith [t.2.2])⟩) ≤ w d₀.fst d₀.snd * (t - σ) := by
      exact e3.trans (le_of_eq c3)
    linarith
  · exfalso
    push Not at hs
    linarith
  · refine (metricGraphDist_le_same_dart _ _ _).trans (le_of_eq ?_)
    show (if d₀.snd = d₀.fst then (σ : ℝ) * w d₀.fst d₀.snd else (1 - σ) * w d₀.fst d₀.snd) *
      |((s : ℝ) - σ) / (1 - σ) - (t - σ) / (1 - σ)| = _
    rw [ite_eq_right hne, show ((s : ℝ) - σ) / (1 - σ) - (t - σ) / (1 - σ) =
      -((t - s) / (1 - σ)) by ring, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h1σ.le)]
    field_simp

end B0082
