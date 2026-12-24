module

public import B0082.Graph.WalkLength

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} (w : V → V → ℝ)

def endpoint (p : G.Dart × unitInterval) (b : Bool) : V := cond b p.1.snd p.1.fst

def endpointDist (p : G.Dart × unitInterval) (b : Bool) : ℝ :=
  cond b (w p.1.fst p.1.snd * (1 - p.2)) (w p.1.fst p.1.snd * p.2)

noncomputable def routeLength (p q : G.Dart × unitInterval) (b c : Bool) : ℝ :=
  endpointDist w p b + weightedDist G w (endpoint p b) (endpoint q c) + endpointDist w q c

noncomputable def minRouteLength (p q : G.Dart × unitInterval) : ℝ :=
  min (min (routeLength w p q false false) (routeLength w p q false true))
    (min (routeLength w p q true false) (routeLength w p q true true))

def reversePoint (p : G.Dart × unitInterval) : G.Dart × unitInterval :=
  (p.1.symm, unitInterval.symm p.2)

open Classical in
theorem metricGraphDist_eq (p q : G.Dart × unitInterval) : metricGraphDist G w p q =
    if p.1 = q.1 then min (w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2|) (minRouteLength w p q)
    else if p.1 = q.1.symm then
      min (w p.1.fst p.1.snd * |(p.2 : ℝ) - (1 - q.2)|) (minRouteLength w p q)
    else minRouteLength w p q := rfl

theorem minRouteLength_le (p q : G.Dart × unitInterval) (b c : Bool) :
    minRouteLength w p q ≤ routeLength w p q b c := by
  unfold minRouteLength
  cases b <;> cases c <;> simp [min_le_iff]

theorem exists_minRouteLength_eq (p q : G.Dart × unitInterval) :
    ∃ b c, minRouteLength w p q = routeLength w p q b c := by
  unfold minRouteLength
  rcases min_choice (min (routeLength w p q false false) (routeLength w p q false true))
    (min (routeLength w p q true false) (routeLength w p q true true)) with h | h <;>
    rw [h]
  · rcases min_choice (routeLength w p q false false) (routeLength w p q false true)
      with h' | h' <;> rw [h']
    exacts [⟨false, false, rfl⟩, ⟨false, true, rfl⟩]
  · rcases min_choice (routeLength w p q true false) (routeLength w p q true true)
      with h' | h' <;> rw [h']
    exacts [⟨true, false, rfl⟩, ⟨true, true, rfl⟩]

theorem metricGraphDist_le_minRouteLength (p q : G.Dart × unitInterval) :
    metricGraphDist G w p q ≤ minRouteLength w p q := by
  rw [metricGraphDist_eq]
  split_ifs
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact le_rfl

theorem metricGraphDist_le_routeLength (p q : G.Dart × unitInterval) (b c : Bool) :
    metricGraphDist G w p q ≤ routeLength w p q b c :=
  (metricGraphDist_le_minRouteLength w p q).trans (minRouteLength_le w p q b c)

theorem metricGraphDist_le_of_eq {p q : G.Dart × unitInterval} (h : p.1 = q.1) :
    metricGraphDist G w p q ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2| := by
  rw [metricGraphDist_eq, ite_eq_left h]
  exact min_le_left _ _

theorem metricGraphDist_le_of_eq_symm {p q : G.Dart × unitInterval} (h : p.1 = q.1.symm) :
    metricGraphDist G w p q ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - (1 - q.2)| := by
  have h' : p.1 ≠ q.1 := fun h'' => q.1.symm_ne (h.symm.trans h'')
  rw [metricGraphDist_eq, ite_eq_right h', ite_eq_left h]
  exact min_le_left _ _

theorem metricGraphDist_cases (p q : G.Dart × unitInterval) :
    metricGraphDist G w p q = minRouteLength w p q ∨
      (p.1 = q.1 ∧ metricGraphDist G w p q = w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2|) ∨
      (p.1 = q.1.symm ∧
        metricGraphDist G w p q = w p.1.fst p.1.snd * |(p.2 : ℝ) - (1 - q.2)|) := by
  rw [metricGraphDist_eq]
  split_ifs with h1 h2
  · rcases min_choice (w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2|) (minRouteLength w p q) with h | h <;>
      rw [h]
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inl rfl
  · rcases min_choice (w p.1.fst p.1.snd * |(p.2 : ℝ) - (1 - q.2)|) (minRouteLength w p q)
      with h | h <;> rw [h]
    · exact Or.inr (Or.inr ⟨h2, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem le_metricGraphDist {p q : G.Dart × unitInterval} {X : ℝ}
    (h1 : ∀ b c, X ≤ routeLength w p q b c)
    (h2 : p.1 = q.1 → X ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2|)
    (h3 : p.1 = q.1.symm → X ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - (1 - q.2)|) :
    X ≤ metricGraphDist G w p q := by
  rcases metricGraphDist_cases w p q with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨b, c, hbc⟩ := exists_minRouteLength_eq w p q
    rw [h, hbc]
    exact h1 b c
  · rw [h']
    exact h2 h
  · rw [h']
    exact h3 h

variable {w}

theorem dartLength_pos (hw : IsEdgeWeight G w) (d : G.Dart) :
    0 < w d.fst d.snd :=
  (hw _ _ d.adj).1

theorem dartLength_symm (hw : IsEdgeWeight G w) (d : G.Dart) :
    w d.symm.fst d.symm.snd = w d.fst d.snd :=
  ((hw _ _ d.adj).2).symm

theorem endpointDist_nonneg (hw : IsEdgeWeight G w)
    (p : G.Dart × unitInterval) (b : Bool) : 0 ≤ endpointDist w p b := by
  have ha := dartLength_pos hw p.1
  have h0 := unitInterval.nonneg p.2
  have h1 := unitInterval.le_one p.2
  cases b
  · exact mul_nonneg ha.le h0
  · exact mul_nonneg ha.le (by linarith)

theorem routeLength_nonneg (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p q : G.Dart × unitInterval) (b c : Bool) :
    0 ≤ routeLength w p q b c := by
  unfold routeLength
  linarith [endpointDist_nonneg hw p b, endpointDist_nonneg hw q c,
    weightedDist_nonneg hw hG (endpoint p b) (endpoint q c)]

theorem metricGraphDist_nonneg (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p q : G.Dart × unitInterval) : 0 ≤ metricGraphDist G w p q :=
  le_metricGraphDist w (fun b c => routeLength_nonneg hw hG p q b c)
    (fun _ => mul_nonneg (dartLength_pos hw _).le (abs_nonneg _))
    (fun _ => mul_nonneg (dartLength_pos hw _).le (abs_nonneg _))

theorem metricGraphDist_self (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p : G.Dart × unitInterval) : metricGraphDist G w p p = 0 := by
  refine le_antisymm ?_ (metricGraphDist_nonneg hw hG p p)
  have := metricGraphDist_le_of_eq w (p := p) (q := p) rfl
  simpa using this

theorem weightedDist_endpoint_le [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (p : G.Dart × unitInterval) (b c : Bool) :
    weightedDist G w (endpoint p b) (endpoint p c) ≤ endpointDist w p b + endpointDist w p c := by
  have hb := endpointDist_nonneg hw p b
  have hc := endpointDist_nonneg hw p c
  have hadj := weightedDist_le_of_adj hw p.1.adj
  cases b <;> cases c
  · rw [endpoint, weightedDist_self hw hG]
    linarith
  · simp only [endpoint, endpointDist, Bool.cond_false, Bool.cond_true]
    linarith
  · simp only [endpoint, endpointDist, Bool.cond_false, Bool.cond_true]
    rw [weightedDist_comm hw hG]
    linarith
  · rw [endpoint, weightedDist_self hw hG]
    linarith

theorem routeLength_comm [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p q : G.Dart × unitInterval) (b c : Bool) :
    routeLength w q p c b = routeLength w p q b c := by
  unfold routeLength
  rw [weightedDist_comm hw hG]
  ring

theorem metricGraphDist_comm_le [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (p q : G.Dart × unitInterval) : metricGraphDist G w q p ≤ metricGraphDist G w p q := by
  rcases metricGraphDist_cases w p q with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨b, c, hbc⟩ := exists_minRouteLength_eq w p q
    rw [h, hbc, ← routeLength_comm hw hG]
    exact metricGraphDist_le_routeLength w q p c b
  · rw [h']
    refine (metricGraphDist_le_of_eq w h.symm).trans (le_of_eq ?_)
    rw [h, abs_sub_comm]
  · rw [h']
    have hq : q.1 = p.1.symm := by rw [h, Dart.symm_symm]
    refine (metricGraphDist_le_of_eq_symm w hq).trans (le_of_eq ?_)
    rw [hq, dartLength_symm hw]
    congr 2
    ring

theorem metricGraphDist_comm [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p q : G.Dart × unitInterval) :
    metricGraphDist G w p q = metricGraphDist G w q p :=
  le_antisymm (metricGraphDist_comm_le hw hG q p) (metricGraphDist_comm_le hw hG p q)

theorem reversePoint_reversePoint (p : G.Dart × unitInterval) :
    reversePoint (reversePoint p) = p := by
  simp [reversePoint, Dart.symm_symm, unitInterval.symm_symm]

theorem endpoint_reversePoint (p : G.Dart × unitInterval) (b : Bool) :
    endpoint (reversePoint p) b = endpoint p (!b) := by
  cases b <;> rfl

theorem endpointDist_reversePoint (hw : IsEdgeWeight G w)
    (p : G.Dart × unitInterval) (b : Bool) :
    endpointDist w (reversePoint p) b = endpointDist w p (!b) := by
  have h := dartLength_symm hw p.1
  cases b
  · simp only [endpointDist, reversePoint, unitInterval.coe_symm_eq, Bool.cond_false,
      Bool.cond_true, Bool.not_false, h]
  · simp only [endpointDist, reversePoint, unitInterval.coe_symm_eq, Bool.cond_false,
      Bool.cond_true, Bool.not_true, h]
    ring

theorem dartLength_reversePoint (hw : IsEdgeWeight G w)
    (p : G.Dart × unitInterval) :
    w (reversePoint p).1.fst (reversePoint p).1.snd = w p.1.fst p.1.snd :=
  dartLength_symm hw p.1

theorem coe_reversePoint (p : G.Dart × unitInterval) :
    ((reversePoint p).2 : ℝ) = 1 - p.2 :=
  unitInterval.coe_symm_eq p.2

theorem metricGraphDist_reversePoint_le [Fintype V]
    (hw : IsEdgeWeight G w)
    (p q : G.Dart × unitInterval) :
    metricGraphDist G w (reversePoint p) q ≤ metricGraphDist G w p q := by
  rcases metricGraphDist_cases w p q with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨b, c, hbc⟩ := exists_minRouteLength_eq w p q
    rw [h, hbc]
    refine (metricGraphDist_le_routeLength w _ q (!b) c).trans (le_of_eq ?_)
    unfold routeLength
    rw [endpoint_reversePoint, endpointDist_reversePoint hw, Bool.not_not]
  · rw [h']
    have hq : (reversePoint p).1 = q.1.symm := by rw [← h]; rfl
    refine (metricGraphDist_le_of_eq_symm w hq).trans (le_of_eq ?_)
    rw [dartLength_reversePoint hw, coe_reversePoint]
    congr 1
    rw [show (1 : ℝ) - p.2 - (1 - q.2) = -((p.2 : ℝ) - q.2) by ring, abs_neg]
  · rw [h']
    have hq : (reversePoint p).1 = q.1 := by
      show p.1.symm = q.1
      rw [h, Dart.symm_symm]
    refine (metricGraphDist_le_of_eq w hq).trans (le_of_eq ?_)
    rw [dartLength_reversePoint hw, coe_reversePoint]
    congr 1
    rw [show (1 : ℝ) - p.2 - q.2 = -((p.2 : ℝ) - (1 - q.2)) by ring, abs_neg]

theorem metricGraphDist_reversePoint_left [Fintype V]
    (hw : IsEdgeWeight G w)
    (p q : G.Dart × unitInterval) :
    metricGraphDist G w (reversePoint p) q = metricGraphDist G w p q := by
  refine le_antisymm (metricGraphDist_reversePoint_le hw p q) ?_
  have := metricGraphDist_reversePoint_le hw (reversePoint p) q
  rwa [reversePoint_reversePoint] at this

theorem metricGraphDist_reversePoint_right [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (p q : G.Dart × unitInterval) :
    metricGraphDist G w p (reversePoint q) = metricGraphDist G w p q := by
  rw [metricGraphDist_comm hw hG, metricGraphDist_reversePoint_left hw,
    metricGraphDist_comm hw hG]

theorem triangle_route_route [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (p q r : G.Dart × unitInterval) (i j k l : Bool) :
    metricGraphDist G w p r ≤ routeLength w p q i j + routeLength w q r k l := by
  refine (metricGraphDist_le_routeLength w p r i l).trans ?_
  unfold routeLength
  have h1 := weightedDist_triangle hw hG (endpoint p i) (endpoint q j) (endpoint r l)
  have h2 := weightedDist_triangle hw hG (endpoint q j) (endpoint q k) (endpoint r l)
  have h3 := weightedDist_endpoint_le hw hG q j k
  linarith

theorem endpointDist_le_of_eq (hw : IsEdgeWeight G w)
    {p q : G.Dart × unitInterval} (h : p.1 = q.1) (b : Bool) :
    endpointDist w p b ≤ w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2| + endpointDist w q b := by
  have ha := dartLength_pos hw p.1
  have hs : (p.2 : ℝ) - q.2 ≤ |(p.2 : ℝ) - q.2| := le_abs_self _
  have ht : (q.2 : ℝ) - p.2 ≤ |(p.2 : ℝ) - q.2| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hq : w q.1.fst q.1.snd = w p.1.fst p.1.snd := by rw [h]
  cases b <;> simp only [endpointDist, Bool.cond_false, Bool.cond_true, hq] <;>
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le, mul_le_mul_of_nonneg_left ht ha.le]

theorem triangle_edge_route [Fintype V] (hw : IsEdgeWeight G w)
    {p q : G.Dart × unitInterval} (h : p.1 = q.1) (r : G.Dart × unitInterval) (k l : Bool) :
    metricGraphDist G w p r ≤
      w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2| + routeLength w q r k l := by
  refine (metricGraphDist_le_routeLength w p r k l).trans ?_
  have he : endpoint p k = endpoint q k := by
    unfold endpoint
    rw [h]
  unfold routeLength
  rw [he]
  linarith [endpointDist_le_of_eq hw h k]

theorem triangle_edge_edge (hw : IsEdgeWeight G w)
    {p q r : G.Dart × unitInterval} (h1 : p.1 = q.1) (h2 : q.1 = r.1) :
    metricGraphDist G w p r ≤
      w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2| + w q.1.fst q.1.snd * |(q.2 : ℝ) - r.2| := by
  refine (metricGraphDist_le_of_eq w (h1.trans h2)).trans ?_
  rw [← h1, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (dartLength_pos hw p.1).le

theorem triangle_of_route_or_edge [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) {p q r : G.Dart × unitInterval}
    (hpq : metricGraphDist G w p q = minRouteLength w p q ∨
      (p.1 = q.1 ∧ metricGraphDist G w p q = w p.1.fst p.1.snd * |(p.2 : ℝ) - q.2|))
    (hqr : metricGraphDist G w q r = minRouteLength w q r ∨
      (q.1 = r.1 ∧ metricGraphDist G w q r = w q.1.fst q.1.snd * |(q.2 : ℝ) - r.2|)) :
    metricGraphDist G w p r ≤ metricGraphDist G w p q + metricGraphDist G w q r := by
  rcases hpq with h | ⟨h, h'⟩ <;> rcases hqr with g | ⟨g, g'⟩
  · obtain ⟨i, j, hij⟩ := exists_minRouteLength_eq w p q
    obtain ⟨k, l, hkl⟩ := exists_minRouteLength_eq w q r
    rw [h, g, hij, hkl]
    exact triangle_route_route hw hG p q r i j k l
  · obtain ⟨i, j, hij⟩ := exists_minRouteLength_eq w p q
    rw [h, g', hij, metricGraphDist_comm hw hG p r, ← routeLength_comm hw hG]
    have := triangle_edge_route hw (p := r) (q := q) g.symm p j i
    rw [abs_sub_comm, show w r.1.fst r.1.snd = w q.1.fst q.1.snd by rw [g]] at this
    linarith
  · obtain ⟨k, l, hkl⟩ := exists_minRouteLength_eq w q r
    rw [h', g, hkl]
    exact triangle_edge_route hw h r k l
  · rw [h', g']
    exact triangle_edge_edge hw h g

theorem metricGraphDist_triangle [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (p q r : G.Dart × unitInterval) :
    metricGraphDist G w p r ≤ metricGraphDist G w p q + metricGraphDist G w q r := by
  have hp : ∃ p' : G.Dart × unitInterval,
      (∀ y, metricGraphDist G w p' y = metricGraphDist G w p y) ∧
      (metricGraphDist G w p' q = minRouteLength w p' q ∨ (p'.1 = q.1 ∧
        metricGraphDist G w p' q = w p'.1.fst p'.1.snd * |(p'.2 : ℝ) - q.2|)) := by
    rcases metricGraphDist_cases w p q with h | h | ⟨h, h'⟩
    · exact ⟨p, fun _ => rfl, Or.inl h⟩
    · exact ⟨p, fun _ => rfl, Or.inr h⟩
    · refine ⟨reversePoint p, metricGraphDist_reversePoint_left hw p, Or.inr ⟨?_, ?_⟩⟩
      · show p.1.symm = q.1
        rw [h, Dart.symm_symm]
      · rw [metricGraphDist_reversePoint_left hw, h', dartLength_reversePoint hw,
          coe_reversePoint]
        congr 1
        rw [show (1 : ℝ) - p.2 - q.2 = -((p.2 : ℝ) - (1 - q.2)) by ring, abs_neg]
  have hr : ∃ r' : G.Dart × unitInterval,
      (∀ x, metricGraphDist G w x r' = metricGraphDist G w x r) ∧
      (metricGraphDist G w q r' = minRouteLength w q r' ∨ (q.1 = r'.1 ∧
        metricGraphDist G w q r' = w q.1.fst q.1.snd * |(q.2 : ℝ) - r'.2|)) := by
    rcases metricGraphDist_cases w q r with h | h | ⟨h, h'⟩
    · exact ⟨r, fun _ => rfl, Or.inl h⟩
    · exact ⟨r, fun _ => rfl, Or.inr h⟩
    · refine ⟨reversePoint r, fun x => metricGraphDist_reversePoint_right hw hG x r,
        Or.inr ⟨h, ?_⟩⟩
      rw [metricGraphDist_reversePoint_right hw hG, h', coe_reversePoint]
  obtain ⟨p', hp1, hp2⟩ := hp
  obtain ⟨r', hr1, hr2⟩ := hr
  have := triangle_of_route_or_edge hw hG hp2 hr2
  rw [hp1, hp1, hr1, hr1] at this
  exact this

end B0082
