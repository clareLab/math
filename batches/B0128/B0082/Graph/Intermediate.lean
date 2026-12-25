module

public import B0082.Graph.MetricGraph

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem metricGraphDist_vertex_le (d d' : G.Dart) :
    metricGraphDist G w (d, 0) (d', 0) ≤ weightedDist G w d.fst d'.fst := by
  have := metricGraphDist_le_routeLength w (d, 0) (d', 0) false false
  simpa [routeLength, endpointDist, endpoint] using this

def vertexPoint (p : G.Dart × unitInterval) (b : Bool) : G.Dart × unitInterval :=
  (cond b p.1.symm p.1, 0)

theorem vertexPoint_fst (p : G.Dart × unitInterval) (b : Bool) :
    (vertexPoint p b).1.fst = endpoint p b := by
  cases b <;> rfl

theorem metricGraphDist_vertexPoint_le (hw : IsEdgeWeight G w)
    (p : G.Dart × unitInterval) (b : Bool) :
    metricGraphDist G w p (vertexPoint p b) ≤ endpointDist w p b := by
  have h0 := unitInterval.nonneg p.2
  have h1 := unitInterval.le_one p.2
  have ha := dartLength_pos hw p.1
  cases b
  · refine (metricGraphDist_le_of_eq w (p := p) (q := vertexPoint p false) rfl).trans (le_of_eq ?_)
    simp [vertexPoint, endpointDist, abs_of_nonneg h0]
  · refine (metricGraphDist_le_of_eq_symm w (q := vertexPoint p true)
      (Dart.symm_symm p.1).symm).trans (le_of_eq ?_)
    simp only [vertexPoint, endpointDist, Bool.cond_true, Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonpos (by linarith)]
    ring

theorem exists_point_of_walk [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) :
    ∀ {u v : V} (W : G.Walk u v) (d₁ d₂ : G.Dart), d₁.fst = u → d₂.fst = v → ∀ τ, 0 ≤ τ →
      τ ≤ dartWalkLength w W → ∃ z, metricGraphDist G w (d₁, 0) z ≤ τ ∧
        metricGraphDist G w z (d₂, 0) ≤ dartWalkLength w W - τ
  | _, _, .nil, d₁, d₂, h₁, h₂, τ, hτ0, hτ => by
    rw [dartWalkLength_nil] at hτ ⊢
    refine ⟨(d₁, 0), ?_, ?_⟩
    · rw [metricGraphDist_self hw hG]
      exact hτ0
    · refine (metricGraphDist_vertex_le d₁ d₂).trans ?_
      rw [h₁, h₂, weightedDist_self hw hG]
      linarith
  | _, _, @Walk.cons _ _ u u' _ h W', d₁, d₂, h₁, h₂, τ, hτ0, hτ => by
    have hω := (hw _ _ h).1
    let d : G.Dart := ⟨(u, u'), h⟩
    have hd : w d.fst d.snd = w u u' := rfl
    rw [dartWalkLength_cons] at hτ ⊢
    have hW' := dartWalkLength_nonneg hw W'
    have e1 : metricGraphDist G w (d₁, 0) (d, 0) ≤ 0 := by
      refine (metricGraphDist_vertex_le d₁ d).trans (le_of_eq ?_)
      rw [h₁]
      exact weightedDist_self hw hG u
    have e2 : metricGraphDist G w (d.symm, 0) (d₂, 0) ≤ dartWalkLength w W' := by
      refine (metricGraphDist_vertex_le d.symm d₂).trans ?_
      rw [h₂]
      exact weightedDist_le hw W'
    by_cases hτω : τ ≤ w u u'
    · let z : G.Dart × unitInterval :=
        (d, ⟨τ / w u u', div_nonneg hτ0 hω.le, (div_le_one hω).mpr hτω⟩)
      have hz : (z.2 : ℝ) = τ / w u u' := rfl
      refine ⟨z, ?_, ?_⟩
      · have e3 : metricGraphDist G w (d, 0) z ≤ τ := by
          refine (metricGraphDist_le_of_eq w (p := (d, 0)) (q := z) rfl).trans (le_of_eq ?_)
          rw [hd, hz, Set.Icc.coe_zero, zero_sub, abs_neg,
            abs_of_nonneg (div_nonneg hτ0 hω.le)]
          field_simp
        linarith [metricGraphDist_triangle hw hG (d₁, 0) (d, 0) z]
      · have e3 : metricGraphDist G w z (d.symm, 0) ≤ w u u' - τ := by
          refine (metricGraphDist_le_of_eq_symm w (p := z) (q := (d.symm, 0))
            (Dart.symm_symm d).symm).trans (le_of_eq ?_)
          rw [show z.1 = d from rfl, hd, hz, Set.Icc.coe_zero, sub_zero,
            abs_of_nonpos (by rw [sub_nonpos, div_le_one hω]; exact hτω)]
          field_simp
          ring
        linarith [metricGraphDist_triangle hw hG z (d.symm, 0) (d₂, 0)]
    · push Not at hτω
      obtain ⟨z, hz1, hz2⟩ := exists_point_of_walk hw hG W' d.symm d₂ rfl h₂ (τ - w u u')
        (by linarith) (by linarith)
      refine ⟨z, ?_, by linarith⟩
      have e3 : metricGraphDist G w (d₁, 0) (d.symm, 0) ≤ w u u' := by
        refine (metricGraphDist_vertex_le d₁ d.symm).trans ?_
        rw [h₁]
        exact weightedDist_le_of_adj hw h
      linarith [metricGraphDist_triangle hw hG (d₁, 0) (d.symm, 0) z]

theorem exists_between_on_dart {p r : G.Dart × unitInterval} (h : p.1 = r.1) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∃ z, metricGraphDist G w p z ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - r.2| * l ∧
      metricGraphDist G w z r ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - r.2| * (1 - l) := by
  have hs0 := unitInterval.nonneg p.2
  have hs1 := unitInterval.le_one p.2
  have ht0 := unitInterval.nonneg r.2
  have ht1 := unitInterval.le_one r.2
  have hx0 : 0 ≤ (p.2 : ℝ) + (r.2 - p.2) * l := by
    nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - l), mul_nonneg ht0 hl0]
  have hx1 : (p.2 : ℝ) + (r.2 - p.2) * l ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hs1 (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_right ht1 hl0]
  let z : G.Dart × unitInterval := (p.1, ⟨(p.2 : ℝ) + (r.2 - p.2) * l, hx0, hx1⟩)
  have hz : (z.2 : ℝ) = p.2 + (r.2 - p.2) * l := rfl
  refine ⟨z, ?_, ?_⟩
  · refine (metricGraphDist_le_of_eq w (p := p) (q := z) rfl).trans (le_of_eq ?_)
    rw [hz, show (p.2 : ℝ) - (p.2 + (r.2 - p.2) * l) = (p.2 - r.2) * l by ring, abs_mul,
      abs_of_nonneg hl0]
    ring
  · refine (metricGraphDist_le_of_eq w (p := z) (q := r) h).trans (le_of_eq ?_)
    rw [show z.1 = p.1 from rfl, hz,
      show (p.2 : ℝ) + (r.2 - p.2) * l - r.2 = (p.2 - r.2) * (1 - l) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l)]
    ring

theorem exists_le_of_eq_dart
    {p r : G.Dart × unitInterval} (h : p.1 = r.1)
    (hpr : metricGraphDist G w p r = w p.1.fst p.1.snd * |(p.2 : ℝ) - r.2|) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ metricGraphDist G w p r) :
    ∃ z, metricGraphDist G w p z ≤ θ ∧ metricGraphDist G w z r ≤ metricGraphDist G w p r - θ := by
  set L := metricGraphDist G w p r
  by_cases hL : L = 0
  · obtain ⟨z, hz1, hz2⟩ := exists_between_on_dart (w := w) h le_rfl zero_le_one
    refine ⟨z, ?_, ?_⟩
    · rw [mul_zero] at hz1
      linarith
    · rw [sub_zero, mul_one, ← hpr] at hz2
      have : θ = 0 := by linarith
      rw [this, sub_zero]
      exact hz2
  · have hLpos : 0 < L := lt_of_le_of_ne (h0.trans h1) (Ne.symm hL)
    obtain ⟨z, hz1, hz2⟩ := exists_between_on_dart (w := w) h (div_nonneg h0 hLpos.le)
      ((div_le_one hLpos).mpr h1)
    rw [← hpr] at hz1 hz2
    refine ⟨z, ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ hL] at hz1
    · rwa [mul_sub, mul_one, mul_div_cancel₀ _ hL] at hz2

theorem exists_le_of_routeLength_left [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    {p r : G.Dart × unitInterval} {b c : Bool}
    (h : metricGraphDist G w p r = routeLength w p r b c) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ endpointDist w p b) :
    ∃ z, metricGraphDist G w p z ≤ θ ∧ metricGraphDist G w z r ≤ metricGraphDist G w p r - θ := by
  have hs0 := unitInterval.nonneg p.2
  have hs1 := unitInterval.le_one p.2
  let r' : G.Dart × unitInterval := (p.1, cond b 1 0)
  have hα : endpointDist w p b = w p.1.fst p.1.snd * |(p.2 : ℝ) - r'.2| := by
    cases b
    · simp [r', endpointDist, abs_of_nonneg hs0]
    · simp only [r', endpointDist, Bool.cond_true, Set.Icc.coe_one]
      rw [abs_of_nonpos (by linarith)]
      ring
  have hr' : metricGraphDist G w r' r ≤
      weightedDist G w (endpoint p b) (endpoint r c) + endpointDist w r c := by
    refine (metricGraphDist_le_routeLength w r' r b c).trans (le_of_eq ?_)
    have e1 : endpointDist w r' b = 0 := by cases b <;> simp [r', endpointDist]
    have e2 : endpoint r' b = endpoint p b := rfl
    rw [routeLength, e1, e2, zero_add]
  set α := endpointDist w p b
  have hα0 : 0 ≤ α := endpointDist_nonneg hw p b
  have hlt : metricGraphDist G w p r = α + weightedDist G w (endpoint p b) (endpoint r c) +
      endpointDist w r c := h
  by_cases hα' : α = 0
  · obtain ⟨z, hz1, hz2⟩ := exists_between_on_dart (w := w) (p := p) (r := r') rfl le_rfl
      zero_le_one
    rw [← hα, hα', mul_zero] at hz1
    rw [← hα, hα', zero_mul] at hz2
    refine ⟨z, by linarith, ?_⟩
    have := metricGraphDist_triangle hw hG z r' r
    linarith
  · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα')
    obtain ⟨z, hz1, hz2⟩ := exists_between_on_dart (w := w) (p := p) (r := r') rfl
      (div_nonneg h0 hαpos.le)
      ((div_le_one hαpos).mpr h1)
    rw [← hα, mul_div_cancel₀ _ hα'] at hz1
    rw [← hα, mul_sub, mul_one, mul_div_cancel₀ _ hα'] at hz2
    refine ⟨z, hz1, ?_⟩
    have := metricGraphDist_triangle hw hG z r' r
    linarith

theorem exists_le_of_routeLength [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    {p r : G.Dart × unitInterval} {b c : Bool}
    (h : metricGraphDist G w p r = routeLength w p r b c) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ metricGraphDist G w p r) :
    ∃ z, metricGraphDist G w p z ≤ θ ∧ metricGraphDist G w z r ≤ metricGraphDist G w p r - θ := by
  have hlt : metricGraphDist G w p r = endpointDist w p b +
      weightedDist G w (endpoint p b) (endpoint r c) + endpointDist w r c := h
  have hα0 := endpointDist_nonneg hw p b
  have hβ0 := endpointDist_nonneg hw r c
  have hΛ0 := weightedDist_nonneg hw hG (endpoint p b) (endpoint r c)
  by_cases hθα : θ ≤ endpointDist w p b
  · exact exists_le_of_routeLength_left hw hG h h0 hθα
  by_cases hθβ : endpointDist w p b + weightedDist G w (endpoint p b) (endpoint r c) ≤ θ
  · have h' : metricGraphDist G w r p = routeLength w r p c b := by
      rw [metricGraphDist_comm hw hG, h, routeLength_comm hw hG]
    obtain ⟨z, hz1, hz2⟩ := exists_le_of_routeLength_left hw hG h'
      (θ := metricGraphDist G w p r - θ) (by linarith) (by linarith)
    rw [metricGraphDist_comm hw hG r p] at hz2
    refine ⟨z, ?_, ?_⟩
    · rw [metricGraphDist_comm hw hG]
      linarith
    · rw [metricGraphDist_comm hw hG]
      exact hz1
  push Not at hθα hθβ
  obtain ⟨W, -, hW⟩ := exists_isPath_dartWalkLength_eq hw hG (endpoint p b) (endpoint r c)
  obtain ⟨z, hz1, hz2⟩ := exists_point_of_walk hw hG W (vertexPoint p b).1 (vertexPoint r c).1
    (vertexPoint_fst p b) (vertexPoint_fst r c) (θ - endpointDist w p b) (by linarith)
    (by linarith)
  have e1 := metricGraphDist_vertexPoint_le hw p b
  have e2 := metricGraphDist_vertexPoint_le hw r c
  rw [metricGraphDist_comm hw hG] at e2
  have t1 := metricGraphDist_triangle hw hG p (vertexPoint p b) z
  have t2 := metricGraphDist_triangle hw hG z (vertexPoint r c) r
  refine ⟨z, ?_, ?_⟩
  · have : metricGraphDist G w (vertexPoint p b) z ≤ θ - endpointDist w p b := hz1
    linarith
  · have : metricGraphDist G w z (vertexPoint r c) ≤
        dartWalkLength w W - (θ - endpointDist w p b) :=
      hz2
    linarith

theorem exists_intermediate [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p r : G.Dart × unitInterval) (θ : ℝ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ metricGraphDist G w p r) :
    ∃ z, metricGraphDist G w p z = θ ∧ metricGraphDist G w z r = metricGraphDist G w p r - θ := by
  have key : ∃ z, metricGraphDist G w p z ≤ θ ∧
      metricGraphDist G w z r ≤ metricGraphDist G w p r - θ := by
    rcases metricGraphDist_cases w p r with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨b, c, hbc⟩ := exists_minRouteLength_eq w p r
      exact exists_le_of_routeLength hw hG (h.trans hbc) h0 h1
    · exact exists_le_of_eq_dart h h' h0 h1
    · have hr : p.1 = (reversePoint r).1 := by
        show p.1 = r.1.symm
        exact h
      have h'' : metricGraphDist G w p (reversePoint r) =
          w p.1.fst p.1.snd * |(p.2 : ℝ) - (reversePoint r).2| := by
        rw [metricGraphDist_reversePoint_right hw hG, h', coe_reversePoint]
      obtain ⟨z, hz1, hz2⟩ := exists_le_of_eq_dart hr h'' h0
        (by rwa [metricGraphDist_reversePoint_right hw hG])
      refine ⟨z, hz1, ?_⟩
      rwa [metricGraphDist_reversePoint_right hw hG,
        metricGraphDist_reversePoint_right hw hG] at hz2
  obtain ⟨z, hz1, hz2⟩ := key
  have := metricGraphDist_triangle hw hG p z r
  exact ⟨z, by linarith, by linarith⟩

end B0082
