module

public import B0082.Distortion.Pieces
public import B0082.Cone.MetricGraph
public import B0082.Network.Distance

@[expose] public section

universe u

namespace B0082

open B0073 B0073.Network

open Real SimpleGraph
open scoped NNReal

section Walks

variable {V : Type} {G : SimpleGraph V}

theorem dartWalkLength_const (ℓ : ℝ) {u v : V} (p : G.Walk u v) :
    dartWalkLength (fun _ _ => ℓ) p = ℓ * p.length := by
  induction p with
  | nil => simp [dartWalkLength]
  | cons h p ih =>
    simp only [dartWalkLength, Walk.darts_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Walk.length_cons]
    push_cast
    ring

theorem mul_le_weightedDist_const {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hG : G.Connected) {u v : V} {n : ℕ}
    (h : ∀ q : G.Walk u v, n ≤ q.length) : ℓ * n ≤ weightedDist G (fun _ _ => ℓ) u v := by
  have : Nonempty (G.Walk u v) := hG.preconnected u v
  refine le_ciInf fun q => ?_
  rw [dartWalkLength_const]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h q) hℓ

theorem one_le_length_of_ne {u v : V} (huv : u ≠ v) (q : G.Walk u v) : 1 ≤ q.length := by
  rcases q with _ | ⟨h, q⟩
  · exact absurd rfl huv
  · simp

theorem le_weightedDist_const {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hG : G.Connected) {u v : V} (huv : u ≠ v) :
    ℓ ≤ weightedDist G (fun _ _ => ℓ) u v := by
  have := mul_le_weightedDist_const hℓ hG (n := 1) (one_le_length_of_ne huv)
  rwa [Nat.cast_one, mul_one] at this

end Walks

theorem exists_cone_points {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hG : G.Connected) (hw : IsEdgeWeight G w)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * π ≤ dartWalkLength w c)
    (hgeo : ∀ d : G.Dart, w d.fst d.snd ≤ weightedDist G w d.fst d.snd)
    (hπ : ∀ d : G.Dart, w d.fst d.snd < π) (hdart : ∀ v, ∃ d : G.Dart, d.fst = v) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : V → ℝ≥0 → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧
      ∀ u v (r s : ℝ≥0), r ≤ 1 → s ≤ 1 → dist (x u r) (x v s) =
        √((r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s * Real.cos (min π (weightedDist G w u v))) := by
  classical
  have h0 := metricGraphDist_self hw hG
  have hs := metricGraphDist_comm hw hG
  have ht := metricGraphDist_triangle hw hG
  let _ : PseudoMetricSpace {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} :=
    coneUnitBallPseudoMetric (metricGraphDist G w) h0 hs ht
  have hdist : ∀ a b : {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1},
      dist a b = euclideanConeDist (metricGraphDist G w) a.1 b.1 := fun _ _ => rfl
  have hB : CompactSpace {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} :=
    compactSpace_coneUnitBall hw hG hdist
  choose dart hdart' using hdart
  have : Nonempty G.Dart := ⟨dart (Classical.arbitrary V)⟩
  obtain ⟨hpieces, hdim⟩ := planar_pieces hw hG hgeo hπ hdist
  refine ⟨SeparationQuotient {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}, inferInstance,
    ⟨?_⟩, fun v r => SeparationQuotient.mk ⟨(min r 1, (dart v, 0)), min_le_right _ _⟩,
    isCATZero_separationQuotient (isCATZero_coneUnitBall (metricGraphDist G w) h0 hs ht
      (euclidean_cone_cat_zero V G w hG hw hC)), hdim, hpieces, fun u v r s hr hs' => ?_⟩
  · rw [← Set.image_univ_of_surjective SeparationQuotient.surjective_mk]
    exact isCompact_univ.image SeparationQuotient.continuous_mk
  · rw [SeparationQuotient.dist_mk, hdist]
    show √(((min r 1 : ℝ≥0) : ℝ) ^ 2 + ((min s 1 : ℝ≥0) : ℝ) ^ 2 -
      2 * ((min r 1 : ℝ≥0) : ℝ) * ((min s 1 : ℝ≥0) : ℝ) *
        Real.cos (min π (metricGraphDist G w (dart u, 0) (dart v, 0)))) = _
    rw [min_eq_left hr, min_eq_left hs', metricGraphDist_vertex hw hG, hdart' u, hdart' v]

theorem distortion_of_network (N : Network) [Nonempty N.S] {M : ℕ} (ι : N.V → Fin M)
    (hι : Function.Injective ι) {ℓ : ℝ} {m r : ℕ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π)
    (hG : N.underlyingGraph.Connected)
    (hcyc : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length)
    (hm : 2 * π ≤ ℓ * m)
    (hpath : ∀ i (q : N.underlyingGraph.Walk (N.src i) (N.snk i)), r ≤ q.length)
    (hr : π ≤ ℓ * r) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i)
    (hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          2 * (Fintype.card N.S : ℝ) ≤ L * ℓ * Fintype.card N.E := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty N.S›
  have hdart : ∀ v, ∃ d : N.underlyingGraph.Dart, d.fst = v := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_cases h : N.src i₀ = v
      · exact ⟨N.snk i₀, fun h' => hterm i₀ (h.trans h'.symm)⟩
      · exact ⟨N.src i₀, h⟩
    obtain ⟨q⟩ := hG.preconnected v u
    rcases q with _ | ⟨h, q⟩
    · exact absurd rfl hu
    · exact ⟨⟨(v, _), h⟩, rfl⟩
  have : Nonempty N.V := ⟨N.src i₀⟩
  obtain ⟨X, hX, hXc, y, hcat, hdim, hpieces, hyd⟩ :=
    exists_cone_points (w := fun _ _ => ℓ) hG (fun _ _ _ => ⟨hℓ0, rfl⟩)
      (fun v c hc => by
        rw [dartWalkLength_const]
        have h := hcyc v c hc
        have h' : (m : ℝ) ≤ c.length := by exact_mod_cast h
        nlinarith)
      (fun d => le_weightedDist_const hℓ0.le hG d.adj.ne) (fun _ => hℓπ) hdart
  have hy1 : ∀ u v, dist (y u 1) (y v 1) =
      √(2 - 2 * Real.cos (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))) := by
    intro u v
    rw [hyd u v 1 1 le_rfl le_rfl]
    congr 1
    push_cast
    ring
  have hlow : ∀ u v (a b : ℝ≥0), a ≤ 1 → b ≤ 1 → |(a : ℝ) - b| ≤ dist (y u a) (y v b) := by
    intro u v a b ha hb
    rw [hyd u v a b ha hb]
    apply Real.abs_le_sqrt
    have hcos := Real.cos_le_one (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))
    have hab : (0 : ℝ) ≤ a * b := mul_nonneg a.2 b.2
    nlinarith
  set v₀ := N.src i₀
  let ρ : Fin M → ℝ≥0 := fun i => ⟨1 / (((i : ℕ) : ℝ) + 2), by positivity⟩
  have hρ : ∀ i, (ρ i : ℝ) = 1 / (((i : ℕ) : ℝ) + 2) := fun _ => rfl
  have hρle : ∀ i, (ρ i : ℝ) ≤ 1 / 2 := by
    intro i
    rw [hρ]
    have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ1 : ∀ i, ρ i ≤ 1 := by
    intro i
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    linarith [hρle i]
  let x : Fin M → X := fun i => if h : ∃ v, ι v = i then y h.choose 1 else y v₀ (ρ i)
  have hxι : ∀ v, x (ι v) = y v 1 := by
    intro v
    have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
    show (if h : ∃ v', ι v' = ι v then y h.choose 1 else y v₀ (ρ (ι v))) = y v 1
    rw [dite_eq_left h, hι h.choose_spec]
  have hxn : ∀ i, (¬∃ v, ι v = i) → x i = y v₀ (ρ i) := fun i h => dite_eq_right h
  have hsess : ∀ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) = 2 := by
    intro i
    rw [hxι, hxι, hy1, min_eq_left (hr.trans (mul_le_weightedDist_const hℓ0.le hG (hpath i))),
      Real.cos_pi, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hedge : ∀ e, dist (x (ι (N.ends e).1)) (x (ι (N.ends e).2)) ≤ ℓ := by
    intro e
    rw [hxι, hxι, hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) (N.ends e).1 (N.ends e).2)
    have hθ0 : 0 ≤ θ := le_min pi_pos.le (weightedDist_nonneg (fun _ _ _ => ⟨hℓ0, rfl⟩) hG _ _)
    have hθℓ : θ ≤ ℓ := (min_le_right _ _).trans (weightedDist_le_of_adj
      (fun _ _ _ => ⟨hℓ0, rfl⟩) (N.adj_of_ends (hloop e)))
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    calc √(2 - 2 * Real.cos θ) ≤ √(θ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = θ := Real.sqrt_sq hθ0
      _ ≤ ℓ := hθℓ
  have hvert : ∀ u v, u ≠ v → 0 < dist (y u 1) (y v 1) := by
    intro u v hne
    rw [hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v)
    have hθ0 : 0 < θ := lt_min pi_pos (hℓ0.trans_le (le_weightedDist_const hℓ0.le hG hne))
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_left _ _) hθ0
    rw [Real.cos_zero] at hcos
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨X, hX, hXc, x, hcat, hdim, hpieces, fun i j hij => ?_, fun d hd L hL => ?_⟩
  · by_cases hi : ∃ v, ι v = i <;> by_cases hj : ∃ v, ι v = j
    · obtain ⟨v, rfl⟩ := hi
      obtain ⟨v', rfl⟩ := hj
      rw [hxι, hxι] at hij
      by_contra hne
      have h := hvert v v' fun h => hne (by rw [h])
      rw [hij, _root_.dist_self] at h
      exact lt_irrefl _ h
    · obtain ⟨v, rfl⟩ := hi
      rw [hxι, hxn j hj] at hij
      have h := hlow v v₀ 1 (ρ j) le_rfl (hρ1 j)
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle j
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · obtain ⟨v, rfl⟩ := hj
      rw [hxι, hxn i hi] at hij
      have h := hlow v₀ v (ρ i) 1 (hρ1 i) le_rfl
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle i
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · rw [hxn i hi, hxn j hj] at hij
      have h := hlow v₀ v₀ (ρ i) (ρ j) (hρ1 i) (hρ1 j)
      rw [hij, _root_.dist_self] at h
      have h' := sub_eq_zero.1 (abs_nonpos_iff.1 h)
      rw [hρ, hρ] at h'
      have h'' : ((i : ℕ) : ℝ) = (j : ℕ) := by
        have hi2 : (0 : ℝ) < ((i : ℕ) : ℝ) + 2 := by positivity
        have hj2 : (0 : ℝ) < ((j : ℕ) : ℝ) + 2 := by positivity
        field_simp at h'
        linarith
      exact Fin.ext (by exact_mod_cast h'')
  · have hQ := hcone d hd
    have hL0 : 0 ≤ L := by
      have h := hL _ _ (hι.ne (hterm i₀))
      rw [hsess] at h
      linarith [h.1, h.2]
    have h1 : 2 * (Fintype.card N.S : ℝ) = ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) := by
      rw [Finset.sum_congr rfl fun i _ => hsess i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    have h2 : ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) ≤
        ∑ i, d (ι (N.src i)) (ι (N.snk i)) :=
      Finset.sum_le_sum fun i _ => (hL _ _ (hι.ne (hterm i))).1
    have h3 : ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) ≤ ∑ _e : N.E, L * ℓ :=
      Finset.sum_le_sum fun e _ =>
        (hL _ _ (hι.ne (hloop e))).2.trans (mul_le_mul_of_nonneg_left (hedge e) hL0)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith

end B0082
