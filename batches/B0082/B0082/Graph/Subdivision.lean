module

public import B0082.Graph.SubdivisionEmbedding

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

section

variable (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ)) (hσ1 : (σ : ℝ) < 1)

theorem embedPoint_of_eq {p : G.Dart × unitInterval} (h : p.1 = d₀) :
    embedPoint d₀ hσ0 hσ1 p = segmentPoint d₀ hσ0 hσ1 p.2 :=
  dite_eq_left h

theorem embedPoint_of_eq_symm {p : G.Dart × unitInterval} (h : p.1 = d₀.symm) :
    embedPoint d₀ hσ0 hσ1 p = segmentPoint d₀ hσ0 hσ1 (unitInterval.symm p.2) := by
  unfold embedPoint
  rw [dite_eq_right (fun h' => d₀.symm_ne (h.symm.trans h')), dite_eq_left h]

theorem embedPoint_of_ne {p : G.Dart × unitInterval} (h₁ : p.1 ≠ d₀) (h₂ : p.1 ≠ d₀.symm) :
    embedPoint d₀ hσ0 hσ1 p =
      (⟨(some p.1.fst, some p.1.snd), edgeSubdivision_adj_of_ne h₁ h₂⟩, p.2) := by
  unfold embedPoint
  rw [dite_eq_right h₁, dite_eq_right h₂]

theorem segmentPoint_of_le {s : unitInterval} (h : (s : ℝ) ≤ σ) :
    (segmentPoint d₀ hσ0 hσ1 s).1 = subdivisionDartLeft d₀ ∧
      ((segmentPoint d₀ hσ0 hσ1 s).2 : ℝ) = s / σ := by
  unfold segmentPoint
  rw [dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem segmentPoint_of_gt {s : unitInterval} (h : (σ : ℝ) < s) :
    (segmentPoint d₀ hσ0 hσ1 s).1 = subdivisionDartRight d₀ ∧
      ((segmentPoint d₀ hσ0 hσ1 s).2 : ℝ) = (s - σ) / (1 - σ) := by
  unfold segmentPoint
  rw [dite_eq_right (not_le.mpr h)]
  exact ⟨rfl, rfl⟩

end

theorem segmentPoint_lipschitz [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) (s t : unitInterval) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (segmentPoint d₀ hσ0 hσ1 s) (segmentPoint d₀ hσ0 hσ1 t) ≤
        w d₀.fst d₀.snd * |(s : ℝ) - t| := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  rcases le_total (s : ℝ) t with h | h
  · refine (segmentPoint_lipschitz_of_le hw hG d₀ hσ0 hσ1 h).trans (le_of_eq ?_)
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [metricGraphDist_comm hw' hG']
    refine (segmentPoint_lipschitz_of_le hw hG d₀ hσ0 hσ1 h).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]

theorem embedPoint_lipschitz [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) (d : G.Dart) (s t : unitInterval) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (embedPoint d₀ hσ0 hσ1 (d, s)) (embedPoint d₀ hσ0 hσ1 (d, t)) ≤
        w d.fst d.snd * |(s : ℝ) - t| := by
  by_cases h₁ : d = d₀
  · subst h₁
    rw [embedPoint_of_eq d hσ0 hσ1 rfl, embedPoint_of_eq d hσ0 hσ1 rfl]
    exact segmentPoint_lipschitz hw hG d hσ0 hσ1 s t
  by_cases h₂ : d = d₀.symm
  · subst h₂
    rw [embedPoint_of_eq_symm d₀ hσ0 hσ1 rfl, embedPoint_of_eq_symm d₀ hσ0 hσ1 rfl]
    refine (segmentPoint_lipschitz hw hG d₀ hσ0 hσ1 _ _).trans (le_of_eq ?_)
    rw [dartLength_symm hw, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      show (1 : ℝ) - s - (1 - t) = -((s : ℝ) - t) by ring, abs_neg]
  · rw [embedPoint_of_ne d₀ hσ0 hσ1 h₁ h₂, embedPoint_of_ne d₀ hσ0 hσ1 h₁ h₂]
    exact metricGraphDist_le_same_dart _ _ _

theorem embedPoint_reversePoint [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d₀ : G.Dart)
    {σ : unitInterval} (hσ0 : 0 < (σ : ℝ)) (hσ1 : (σ : ℝ) < 1) (p : G.Dart × unitInterval) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (embedPoint d₀ hσ0 hσ1 p) (embedPoint d₀ hσ0 hσ1 (reversePoint p)) = 0 := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  obtain ⟨d, s⟩ := p
  by_cases h₁ : d = d₀
  · subst h₁
    rw [embedPoint_of_eq d hσ0 hσ1 rfl, embedPoint_of_eq_symm d hσ0 hσ1 rfl]
    show metricGraphDist _ _ (segmentPoint d hσ0 hσ1 s)
      (segmentPoint d hσ0 hσ1 (unitInterval.symm (unitInterval.symm s))) = 0
    rw [unitInterval.symm_symm]
    exact metricGraphDist_self hw' hG' _
  by_cases h₂ : d = d₀.symm
  · subst h₂
    rw [embedPoint_of_eq_symm d₀ hσ0 hσ1 rfl, embedPoint_of_eq d₀ hσ0 hσ1 (Dart.symm_symm d₀)]
    exact metricGraphDist_self hw' hG' _
  · have h₁' : (reversePoint (d, s)).1 ≠ d₀ := fun h => h₂ (by
      rw [← h]
      exact (Dart.symm_symm d).symm)
    have h₂' : (reversePoint (d, s)).1 ≠ d₀.symm := fun h => h₁ (by
      have e : d.symm = d₀.symm := h
      rw [← Dart.symm_symm d, e, Dart.symm_symm])
    rw [embedPoint_of_ne d₀ hσ0 hσ1 h₁ h₂, embedPoint_of_ne d₀ hσ0 hσ1 h₁' h₂']
    exact metricGraphDist_reversePoint_self hw' hG' _

theorem embedPoint_vertex [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) (d : G.Dart) :
    ∃ e : (edgeSubdivision G d₀.fst d₀.snd).Dart, e.fst = some d.fst ∧
      metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
        (embedPoint d₀ hσ0 hσ1 (d, 0)) (e, 0) = 0 := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  by_cases h₁ : d = d₀
  · subst h₁
    rw [embedPoint_of_eq d hσ0 hσ1 rfl]
    obtain ⟨e1, e2⟩ := segmentPoint_of_le d hσ0 hσ1 (s := 0) (by simp [hσ0.le])
    refine ⟨subdivisionDartLeft d, rfl, ?_⟩
    show metricGraphDist _ _ ((segmentPoint d hσ0 hσ1 0).1, (segmentPoint d hσ0 hσ1 0).2) _ = 0
    rw [e1]
    exact metricGraphDist_eq_zero_of_coe_eq hw' hG' _ (by rw [e2]; simp)
  by_cases h₂ : d = d₀.symm
  · subst h₂
    rw [embedPoint_of_eq_symm d₀ hσ0 hσ1 rfl]
    obtain ⟨e1, e2⟩ := segmentPoint_of_gt d₀ hσ0 hσ1 (s := unitInterval.symm 0)
      (by simp [hσ1])
    refine ⟨(subdivisionDartRight d₀).symm, rfl, ?_⟩
    show metricGraphDist _ _ ((segmentPoint d₀ hσ0 hσ1 (unitInterval.symm 0)).1,
      (segmentPoint d₀ hσ0 hσ1 (unitInterval.symm 0)).2) _ = 0
    rw [e1]
    have z1 := metricGraphDist_eq_zero_of_coe_eq hw' hG' (subdivisionDartRight d₀)
      (u := (segmentPoint d₀ hσ0 hσ1 (unitInterval.symm 0)).2) (u' := 1)
      (by rw [e2, unitInterval.coe_symm_eq]; field_simp [show (1 : ℝ) - σ ≠ 0 by linarith]; simp)
    have z2 := metricGraphDist_reversePoint_self hw' hG' (subdivisionDartRight d₀, 1)
    rw [reversePoint, unitInterval.symm_one] at z2
    have t := metricGraphDist_triangle hw' hG'
      (subdivisionDartRight d₀, (segmentPoint d₀ hσ0 hσ1 (unitInterval.symm 0)).2)
      (subdivisionDartRight d₀, 1) ((subdivisionDartRight d₀).symm, 0)
    linarith [metricGraphDist_nonneg hw' hG'
      (subdivisionDartRight d₀, (segmentPoint d₀ hσ0 hσ1 (unitInterval.symm 0)).2)
      ((subdivisionDartRight d₀).symm, 0)]
  · rw [embedPoint_of_ne d₀ hσ0 hσ1 h₁ h₂]
    exact ⟨_, rfl, metricGraphDist_self hw' hG' _⟩

theorem embedPoint_vertex_eq_zero [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d₀ : G.Dart)
    {σ : unitInterval} (hσ0 : 0 < (σ : ℝ)) (hσ1 : (σ : ℝ) < 1) (d d' : G.Dart)
    (h : d.fst = d'.fst) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (embedPoint d₀ hσ0 hσ1 (d, 0)) (embedPoint d₀ hσ0 hσ1 (d', 0)) = 0 := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  obtain ⟨e, he, he0⟩ := embedPoint_vertex hw hG d₀ hσ0 hσ1 d
  obtain ⟨e', he', he0'⟩ := embedPoint_vertex hw hG d₀ hσ0 hσ1 d'
  have z := metricGraphDist_vertex_eq_zero hw' hG' (d := e) (d' := e') (by rw [he, he', h])
  have t1 := metricGraphDist_triangle hw' hG' (embedPoint d₀ hσ0 hσ1 (d, 0)) (e, 0)
    (embedPoint d₀ hσ0 hσ1 (d', 0))
  have t2 := metricGraphDist_triangle hw' hG' (e, 0) (e', 0) (embedPoint d₀ hσ0 hσ1 (d', 0))
  rw [metricGraphDist_comm hw' hG' (e', 0)] at t2
  linarith [metricGraphDist_nonneg hw' hG' (embedPoint d₀ hσ0 hσ1 (d, 0))
    (embedPoint d₀ hσ0 hσ1 (d', 0))]

theorem projectPoint_embedPoint [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d₀ : G.Dart)
    {σ : unitInterval} (hσ0 : 0 < (σ : ℝ)) (hσ1 : (σ : ℝ) < 1) (p : G.Dart × unitInterval) :
    metricGraphDist G w (projectPoint d₀ σ (embedPoint d₀ hσ0 hσ1 p)) p = 0 := by
  obtain ⟨d, s⟩ := p
  by_cases h₁ : d = d₀
  · subst h₁
    rw [embedPoint_of_eq d hσ0 hσ1 rfl, projectPoint_segmentPoint]
    exact metricGraphDist_self hw hG _
  by_cases h₂ : d = d₀.symm
  · subst h₂
    rw [embedPoint_of_eq_symm d₀ hσ0 hσ1 rfl, projectPoint_segmentPoint,
      metricGraphDist_comm hw hG]
    have := metricGraphDist_reversePoint_self hw hG (d₀.symm, s)
    rwa [reversePoint, Dart.symm_symm] at this
  · rw [embedPoint_of_ne d₀ hσ0 hσ1 h₁ h₂]
    exact metricGraphDist_self hw hG _

theorem projectPoint_vertex_eq_zero [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d₀ : G.Dart)
    (σ : unitInterval) (d d' : (edgeSubdivision G d₀.fst d₀.snd).Dart) (h : d.fst = d'.fst) :
    metricGraphDist G w (projectPoint d₀ σ (d, 0)) (projectPoint d₀ σ (d', 0)) = 0 := by
  rcases projectPoint_vertex hw hG d₀ σ d with ⟨hd, e⟩ | ⟨a, ha, e, hea, he⟩ <;>
    rcases projectPoint_vertex hw hG d₀ σ d' with ⟨hd', e'⟩ | ⟨a', ha', e', hea', he'⟩
  · rw [e, e']
    exact metricGraphDist_self hw hG _
  · rw [h, ha'] at hd
    exact absurd hd (by simp)
  · rw [← h, ha] at hd'
    exact absurd hd' (by simp)
  · have haa : a = a' := Option.some.inj (ha.symm.trans (h.trans ha'))
    have z := metricGraphDist_vertex_eq_zero hw hG (d := e) (d' := e') (by rw [hea, hea', haa])
    have t1 := metricGraphDist_triangle hw hG (projectPoint d₀ σ (d, 0)) (e, 0)
      (projectPoint d₀ σ (d', 0))
    have t2 := metricGraphDist_triangle hw hG (e, 0) (e', 0) (projectPoint d₀ σ (d', 0))
    rw [metricGraphDist_comm hw hG (e', 0)] at t2
    linarith [metricGraphDist_nonneg hw hG (projectPoint d₀ σ (d, 0))
      (projectPoint d₀ σ (d', 0))]

theorem embedPoint_isometry [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) (p q : G.Dart × unitInterval) :
    metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
      (embedPoint d₀ hσ0 hσ1 p) (embedPoint d₀ hσ0 hσ1 q) = metricGraphDist G w p q := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  refine le_antisymm ?_ ?_
  · exact le_metricGraphDist_of_constraints hw hG
      (fun p q => metricGraphDist (edgeSubdivision G d₀.fst d₀.snd)
        (edgeSubdivisionWeight w d₀.fst d₀.snd σ) (embedPoint d₀ hσ0 hσ1 p)
          (embedPoint d₀ hσ0 hσ1 q))
      (fun _ _ => metricGraphDist_comm hw' hG' _ _)
      (fun _ _ _ => metricGraphDist_triangle hw' hG' _ _ _)
      (embedPoint_lipschitz hw hG d₀ hσ0 hσ1) (embedPoint_reversePoint hw hG d₀ hσ0 hσ1)
      (embedPoint_vertex_eq_zero hw hG d₀ hσ0 hσ1) p q
  · have h : metricGraphDist G w (projectPoint d₀ σ (embedPoint d₀ hσ0 hσ1 p))
        (projectPoint d₀ σ (embedPoint d₀ hσ0 hσ1 q)) ≤
        metricGraphDist (edgeSubdivision G d₀.fst d₀.snd)
          (edgeSubdivisionWeight w d₀.fst d₀.snd σ) (embedPoint d₀ hσ0 hσ1 p)
            (embedPoint d₀ hσ0 hσ1 q) :=
      le_metricGraphDist_of_constraints hw' hG'
        (fun p' q' => metricGraphDist G w (projectPoint d₀ σ p') (projectPoint d₀ σ q'))
        (fun _ _ => metricGraphDist_comm hw hG _ _)
        (fun _ _ _ => metricGraphDist_triangle hw hG _ _ _)
        (projectPoint_lipschitz hw d₀ σ) (projectPoint_reversePoint hw hG d₀ σ)
        (projectPoint_vertex_eq_zero hw hG d₀ σ) _ _
    rwa [dist_congr_of_zero (metricGraphDist_comm hw hG) (metricGraphDist_triangle hw hG)
      (projectPoint_embedPoint hw hG d₀ hσ0 hσ1 p)
      (projectPoint_embedPoint hw hG d₀ hσ0 hσ1 q)] at h

theorem embedPoint_inserted [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1) :
    ∃ e : (edgeSubdivision G d₀.fst d₀.snd).Dart,
      metricGraphDist (edgeSubdivision G d₀.fst d₀.snd) (edgeSubdivisionWeight w d₀.fst d₀.snd σ)
        (embedPoint d₀ hσ0 hσ1 (d₀, σ)) (e, 0) = 0 := by
  have hw' := edgeSubdivision_weight_pos hw d₀ hσ0 hσ1
  have hG' := edgeSubdivision_connected hG d₀
  rw [embedPoint_of_eq d₀ hσ0 hσ1 rfl]
  obtain ⟨e1, e2⟩ := segmentPoint_of_le d₀ hσ0 hσ1 (s := σ) le_rfl
  refine ⟨(subdivisionDartLeft d₀).symm, ?_⟩
  show metricGraphDist _ _ ((segmentPoint d₀ hσ0 hσ1 σ).1, (segmentPoint d₀ hσ0 hσ1 σ).2) _ = 0
  rw [e1]
  have z1 := metricGraphDist_eq_zero_of_coe_eq hw' hG' (subdivisionDartLeft d₀)
    (u := (segmentPoint d₀ hσ0 hσ1 σ).2) (u' := 1) (by rw [e2, div_self hσ0.ne']; simp)
  have z2 := metricGraphDist_reversePoint_self hw' hG' (subdivisionDartLeft d₀, 1)
  rw [reversePoint, unitInterval.symm_one] at z2
  have t := metricGraphDist_triangle hw' hG'
    (subdivisionDartLeft d₀, (segmentPoint d₀ hσ0 hσ1 σ).2)
    (subdivisionDartLeft d₀, 1) ((subdivisionDartLeft d₀).symm, 0)
  linarith [metricGraphDist_nonneg hw' hG'
    (subdivisionDartLeft d₀, (segmentPoint d₀ hσ0 hσ1 σ).2) ((subdivisionDartLeft d₀).symm, 0)]

end B0082
