module

public import B0082.Graph.SubdivisionCycle
public import B0082.Cone.CATZero

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem one_sub_mem_unitInterval {t : ℝ} (ht : t ∈ unitInterval) : 1 - t ∈ unitInterval :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

open Classical in
noncomputable def subdivisionProjection (d₀ : G.Dart) (σ : unitInterval) :
    (x y : Option V) → (edgeSubdivision G d₀.fst d₀.snd).Adj x y → unitInterval →
      G.Dart × unitInterval
  | some a, some b, h, t => (⟨(a, b), h.1⟩, t)
  | none, some b, _, t => if b = d₀.fst then
      (d₀, ⟨σ * (1 - t), unitInterval.mul_mem σ.2 (one_sub_mem_unitInterval t.2)⟩)
    else (d₀, ⟨1 - (1 - σ) * (1 - t), one_sub_mem_unitInterval
      (unitInterval.mul_mem (one_sub_mem_unitInterval σ.2)
        (one_sub_mem_unitInterval t.2))⟩)
  | some a, none, _, t => if a = d₀.fst then
      (d₀, ⟨σ * t, unitInterval.mul_mem σ.2 t.2⟩)
    else (d₀, ⟨1 - (1 - σ) * t, one_sub_mem_unitInterval
      (unitInterval.mul_mem (one_sub_mem_unitInterval σ.2) t.2)⟩)
  | none, none, h, _ => h.elim

noncomputable def projectPoint (d₀ : G.Dart) (σ : unitInterval)
    (p : (edgeSubdivision G d₀.fst d₀.snd).Dart × unitInterval) : G.Dart × unitInterval :=
  subdivisionProjection d₀ σ p.1.fst p.1.snd p.1.adj p.2

def subdivisionDartLeft (d₀ : G.Dart) : (edgeSubdivision G d₀.fst d₀.snd).Dart :=
  ⟨(some d₀.fst, none), Or.inl rfl⟩

def subdivisionDartRight (d₀ : G.Dart) : (edgeSubdivision G d₀.fst d₀.snd).Dart :=
  ⟨(none, some d₀.snd), Or.inr rfl⟩

noncomputable def segmentPoint (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1)
    (s : unitInterval) : (edgeSubdivision G d₀.fst d₀.snd).Dart × unitInterval :=
  if h : (s : ℝ) ≤ σ then
    (subdivisionDartLeft d₀, ⟨s / σ, div_nonneg s.2.1 hσ0.le, (div_le_one hσ0).mpr h⟩)
  else
    (subdivisionDartRight d₀, ⟨(s - σ) / (1 - σ), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [s.2.2])⟩)

theorem edgeSubdivision_adj_of_ne {d d₀ : G.Dart} (h₁ : d ≠ d₀) (h₂ : d ≠ d₀.symm) :
    (edgeSubdivision G d₀.fst d₀.snd).Adj (some d.fst) (some d.snd) := by
  refine ⟨d.adj, fun he => ?_⟩
  rcases (dart_edge_eq_iff d d₀).mp he with h | h
  · exact h₁ h
  · exact h₂ h

open Classical in
noncomputable def embedPoint (d₀ : G.Dart) {σ : unitInterval} (hσ0 : 0 < (σ : ℝ))
    (hσ1 : (σ : ℝ) < 1)
    (p : G.Dart × unitInterval) : (edgeSubdivision G d₀.fst d₀.snd).Dart × unitInterval :=
  if h₁ : p.1 = d₀ then segmentPoint d₀ hσ0 hσ1 p.2
  else if h₂ : p.1 = d₀.symm then segmentPoint d₀ hσ0 hσ1 (unitInterval.symm p.2)
  else (⟨(some p.1.fst, some p.1.snd), edgeSubdivision_adj_of_ne h₁ h₂⟩, p.2)

theorem metricGraphDist_eq_zero_of_coe_eq [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (d : G.Dart)
    {u u' : unitInterval} (h : (u : ℝ) = u') : metricGraphDist G w (d, u) (d, u') = 0 := by
  refine le_antisymm ((metricGraphDist_le_of_eq w (p := (d, u)) (q := (d, u')) rfl).trans ?_)
    (metricGraphDist_nonneg hw hG _ _)
  rw [h, sub_self, abs_zero, mul_zero]

theorem metricGraphDist_le_same_dart (d : G.Dart) (u v : unitInterval) :
    metricGraphDist G w (d, u) (d, v) ≤ w d.fst d.snd * |(u : ℝ) - v| :=
  metricGraphDist_le_of_eq w (p := (d, u)) (q := (d, v)) rfl

theorem projectPoint_lipschitz [Fintype V] (hw : IsEdgeWeight G w)
    (d₀ : G.Dart) (σ : unitInterval) (d' : (edgeSubdivision G d₀.fst d₀.snd).Dart)
    (s t : unitInterval) :
    metricGraphDist G w (projectPoint d₀ σ (d', s)) (projectPoint d₀ σ (d', t)) ≤
      edgeSubdivisionWeight w d₀.fst d₀.snd σ d'.fst d'.snd * |(s : ℝ) - t| := by
  have hσ0 := unitInterval.nonneg σ
  have hσ1 := unitInterval.le_one σ
  have hω := (hw _ _ d₀.adj).1
  obtain ⟨⟨x, y⟩, h⟩ := d'
  cases x with
  | none =>
    cases y with
    | none => exact h.elim
    | some b =>
      simp only [projectPoint, subdivisionProjection, edgeSubdivisionWeight]
      split_ifs
      · refine (metricGraphDist_le_same_dart d₀ _ _).trans (le_of_eq ?_)
        show w d₀.fst d₀.snd * |σ * (1 - (s : ℝ)) - σ * (1 - t)| = _
        rw [show (σ : ℝ) * (1 - s) - σ * (1 - t) = σ * (t - s) by ring, abs_mul,
          abs_of_nonneg hσ0, abs_sub_comm]
        ring
      · refine (metricGraphDist_le_same_dart d₀ _ _).trans (le_of_eq ?_)
        show w d₀.fst d₀.snd * |1 - (1 - σ) * (1 - (s : ℝ)) - (1 - (1 - σ) * (1 - t))| = _
        rw [show 1 - (1 - (σ : ℝ)) * (1 - s) - (1 - (1 - σ) * (1 - t)) = (1 - σ) * (s - t) by
          ring, abs_mul, abs_of_nonneg (by linarith)]
        ring
  | some a =>
    cases y with
    | none =>
      simp only [projectPoint, subdivisionProjection, edgeSubdivisionWeight]
      split_ifs
      · refine (metricGraphDist_le_same_dart d₀ _ _).trans (le_of_eq ?_)
        show w d₀.fst d₀.snd * |σ * (s : ℝ) - σ * t| = _
        rw [show (σ : ℝ) * s - σ * t = σ * (s - t) by ring, abs_mul, abs_of_nonneg hσ0]
        ring
      · refine (metricGraphDist_le_same_dart d₀ _ _).trans (le_of_eq ?_)
        show w d₀.fst d₀.snd * |1 - (1 - σ) * (s : ℝ) - (1 - (1 - σ) * t)| = _
        rw [show 1 - (1 - (σ : ℝ)) * s - (1 - (1 - σ) * t) = (1 - σ) * (t - s) by ring,
          abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
        ring
    | some b => exact metricGraphDist_le_of_eq w rfl

theorem projectPoint_reversePoint [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (d₀ : G.Dart) (σ : unitInterval) (p : (edgeSubdivision G d₀.fst d₀.snd).Dart × unitInterval) :
    metricGraphDist G w (projectPoint d₀ σ p) (projectPoint d₀ σ (reversePoint p)) = 0 := by
  obtain ⟨⟨⟨x, y⟩, h⟩, t⟩ := p
  cases x with
  | none =>
    cases y with
    | none => exact h.elim
    | some b =>
      simp only [projectPoint, reversePoint, Dart.symm, Prod.swap, subdivisionProjection]
      split_ifs
      · exact metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by simp [unitInterval.coe_symm_eq])
      · exact metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by simp [unitInterval.coe_symm_eq])
  | some a =>
    cases y with
    | none =>
      simp only [projectPoint, reversePoint, Dart.symm, Prod.swap, subdivisionProjection]
      split_ifs
      · exact metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by simp [unitInterval.coe_symm_eq])
      · exact metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by simp [unitInterval.coe_symm_eq])
    | some b => exact metricGraphDist_reversePoint_self hw hG (⟨(a, b), h.1⟩, t)

theorem projectPoint_vertex [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d₀ : G.Dart) (σ : unitInterval)
    (d' : (edgeSubdivision G d₀.fst d₀.snd).Dart) :
    (d'.fst = none ∧ projectPoint d₀ σ (d', 0) = (d₀, σ)) ∨
      ∃ a, d'.fst = some a ∧ ∃ e : G.Dart, e.fst = a ∧
        metricGraphDist G w (projectPoint d₀ σ (d', 0)) (e, 0) = 0 := by
  obtain ⟨⟨x, y⟩, h⟩ := d'
  cases x with
  | none =>
    cases y with
    | none => exact h.elim
    | some b =>
      left
      refine ⟨rfl, ?_⟩
      simp only [projectPoint, subdivisionProjection]
      split_ifs
      · exact Prod.ext rfl (Subtype.ext (by simp))
      · exact Prod.ext rfl (Subtype.ext (by simp))
  | some a =>
    right
    refine ⟨a, rfl, ?_⟩
    cases y with
    | none =>
      simp only [projectPoint, subdivisionProjection]
      split_ifs with ha
      · refine ⟨d₀, ha.symm, metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by simp)⟩
      · have ha' : a = d₀.snd := h.resolve_left ha
        refine ⟨d₀.symm, ha'.symm, ?_⟩
        have e := metricGraphDist_reversePoint_self hw hG (d₀, (1 : unitInterval))
        rw [reversePoint, unitInterval.symm_one] at e
        rw [← e]
        congr 2
        exact Subtype.ext (by simp)
    | some b => exact ⟨⟨(a, b), h.1⟩, rfl, metricGraphDist_self hw hG _⟩

end B0082
