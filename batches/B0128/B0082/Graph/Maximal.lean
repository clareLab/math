module

public import B0082.Graph.Intermediate

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem le_dartWalkLength_of_constraints (ρ : G.Dart × unitInterval → G.Dart × unitInterval → ℝ)
    (hρt : ∀ p q r, ρ p r ≤ ρ p q + ρ q r)
    (K2 : ∀ (d : G.Dart) (s t : unitInterval), ρ (d, s) (d, t) ≤ w d.fst d.snd * |(s : ℝ) - t|)
    (K3 : ∀ p, ρ p (reversePoint p) = 0)
    (K4 : ∀ d d' : G.Dart, d.fst = d'.fst → ρ (d, 0) (d', 0) = 0) :
    ∀ {u v : V} (W : G.Walk u v) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = v →
      ρ (d₁, 0) (d₂, 0) ≤ dartWalkLength w W
  | _, _, .nil, d₁, d₂, h₁, h₂ => by
    rw [dartWalkLength_nil, K4 d₁ d₂ (h₁.trans h₂.symm)]
  | _, _, @Walk.cons _ _ u u' _ h W', d₁, d₂, h₁, h₂ => by
    let d : G.Dart := ⟨(u, u'), h⟩
    have e1 : ρ (d₁, 0) (d, 0) = 0 := K4 d₁ d h₁
    have e2 : ρ (d, 0) (d, 1) ≤ w u u' := by
      have := K2 d 0 1
      simpa using this
    have e3 : ρ (d, 1) (d.symm, 0) = 0 := by
      have := K3 (d, 1)
      rwa [reversePoint, unitInterval.symm_one] at this
    have e4 := le_dartWalkLength_of_constraints ρ hρt K2 K3 K4 W' d.symm d₂ rfl h₂
    have t1 := hρt (d₁, 0) (d, 0) (d₂, 0)
    have t2 := hρt (d, 0) (d, 1) (d₂, 0)
    have t3 := hρt (d, 1) (d.symm, 0) (d₂, 0)
    rw [dartWalkLength_cons]
    linarith

theorem le_metricGraphDist_of_constraints [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (ρ : G.Dart × unitInterval → G.Dart × unitInterval → ℝ) (hρs : ∀ p q, ρ p q = ρ q p)
    (hρt : ∀ p q r, ρ p r ≤ ρ p q + ρ q r)
    (K2 : ∀ (d : G.Dart) (s t : unitInterval), ρ (d, s) (d, t) ≤ w d.fst d.snd * |(s : ℝ) - t|)
    (K3 : ∀ p, ρ p (reversePoint p) = 0)
    (K4 : ∀ d d' : G.Dart, d.fst = d'.fst → ρ (d, 0) (d', 0) = 0)
    (p q : G.Dart × unitInterval) : ρ p q ≤ metricGraphDist G w p q := by
  have hv : ∀ (x : G.Dart × unitInterval) (b : Bool),
      ρ x (vertexPoint x b) ≤ endpointDist w x b := by
    intro x b
    have h0 := unitInterval.nonneg x.2
    have h1 := unitInterval.le_one x.2
    cases b
    · have := K2 x.1 x.2 0
      simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg h0] at this
      exact this
    · have e1 := K2 x.1 x.2 1
      have e2 := K3 (x.1, 1)
      rw [reversePoint, unitInterval.symm_one] at e2
      have e3 := hρt (x.1, x.2) (x.1, 1) (x.1.symm, 0)
      simp only [Set.Icc.coe_one, abs_of_nonpos (by linarith : (x.2 : ℝ) - 1 ≤ 0)] at e1
      show ρ x (x.1.symm, 0) ≤ w x.1.fst x.1.snd * (1 - x.2)
      linarith
  refine le_metricGraphDist w (fun b c => ?_) (fun h => ?_) (fun h => ?_)
  · obtain ⟨W, -, hW⟩ := exists_isPath_dartWalkLength_eq hw hG (endpoint p b) (endpoint q c)
    have e1 := hv p b
    have e2 := hv q c
    rw [hρs] at e2
    have e3 := le_dartWalkLength_of_constraints ρ hρt K2 K3 K4 W (vertexPoint p b).1
      (vertexPoint q c).1 (vertexPoint_fst p b) (vertexPoint_fst q c)
    have t1 := hρt p (vertexPoint p b) q
    have t2 := hρt (vertexPoint p b) (vertexPoint q c) q
    have : ρ (vertexPoint p b) (vertexPoint q c) ≤ dartWalkLength w W := e3
    unfold routeLength
    linarith
  · have := K2 p.1 p.2 q.2
    rwa [show (p.1, q.2) = q from Prod.ext h rfl] at this
  · have e1 := K2 p.1 p.2 (reversePoint q).2
    rw [show (p.1, (reversePoint q).2) = reversePoint q from Prod.ext (by rw [h]; rfl) rfl,
      coe_reversePoint] at e1
    have e2 := K3 q
    rw [hρs] at e2
    have := hρt p (reversePoint q) q
    linarith

theorem metricGraphDist_vertex [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (d d' : G.Dart) :
    metricGraphDist G w (d, 0) (d', 0) = weightedDist G w d.fst d'.fst := by
  refine le_antisymm (metricGraphDist_vertex_le d d') ?_
  refine le_metricGraphDist w (fun b c => ?_) (fun h => ?_) (fun h => ?_)
  · have e1 := weightedDist_endpoint_le hw hG (d, 0) false b
    have e2 := weightedDist_endpoint_le hw hG (d', 0) c false
    have t1 := weightedDist_triangle hw hG d.fst (endpoint (d, 0) b) d'.fst
    have t2 := weightedDist_triangle hw hG (endpoint (d, 0) b) (endpoint (d', 0) c) d'.fst
    have z1 : endpointDist w (d, 0) false = 0 := by simp [endpointDist]
    have z2 : endpointDist w (d', 0) false = 0 := by simp [endpointDist]
    have f1 : endpoint ((d, 0) : G.Dart × unitInterval) false = d.fst := rfl
    have f2 : endpoint ((d', 0) : G.Dart × unitInterval) false = d'.fst := rfl
    rw [f1, z1] at e1
    rw [f2, z2] at e2
    unfold routeLength
    linarith
  · have h' : d = d' := h
    rw [← h', weightedDist_self hw hG]
    exact mul_nonneg (dartLength_pos hw d).le (abs_nonneg _)
  · have h' : d = d'.symm := h
    have hf : d'.fst = d.snd := by rw [h']; rfl
    rw [hf]
    refine (weightedDist_le_of_adj hw d.adj).trans (le_of_eq ?_)
    simp

theorem metricGraphDist_reversePoint_self [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (p : G.Dart × unitInterval) : metricGraphDist G w p (reversePoint p) = 0 := by
  rw [metricGraphDist_reversePoint_right hw hG, metricGraphDist_self hw hG]

theorem metricGraphDist_vertex_eq_zero [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) {d d' : G.Dart}
    (h : d.fst = d'.fst) : metricGraphDist G w (d, 0) (d', 0) = 0 := by
  rw [metricGraphDist_vertex hw hG, h, weightedDist_self hw hG]

end B0082
