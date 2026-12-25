module

public import B0082.Graph.Subdivision

@[expose] public section

namespace B0082

open SimpleGraph

theorem exists_subdivision_vertex {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c)
    (p₀ : G.Dart × unitInterval) :
    ∃ (V' : Type) (_ : Fintype V') (G' : SimpleGraph V') (w' : V' → V' → ℝ),
      IsEdgeWeight G' w' ∧ G'.Connected ∧
      (∀ v (c : G'.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w' c) ∧
      ∃ Ψ : G.Dart × unitInterval → G'.Dart × unitInterval,
        (∀ a b, metricGraphDist G' w' (Ψ a) (Ψ b) = metricGraphDist G w a b) ∧
        (∃ e : G'.Dart, metricGraphDist G' w' (Ψ p₀) (e, 0) = 0) ∧
        ∀ d : G.Dart, ∃ e : G'.Dart, metricGraphDist G' w' (Ψ (d, 0)) (e, 0) = 0 := by
  obtain ⟨d₀, s⟩ := p₀
  rcases eq_or_lt_of_le (unitInterval.nonneg s) with h0 | h0
  · refine ⟨V, inferInstance, G, w, hw, hG, hC, id, fun _ _ => rfl, ⟨d₀, ?_⟩,
      fun d => ⟨d, metricGraphDist_self hw hG _⟩⟩
    exact metricGraphDist_eq_zero_of_coe_eq hw hG d₀ (by rw [← h0]; simp)
  rcases eq_or_lt_of_le (unitInterval.le_one s) with h1 | h1
  · refine ⟨V, inferInstance, G, w, hw, hG, hC, id, fun _ _ => rfl, ⟨d₀.symm, ?_⟩,
      fun d => ⟨d, metricGraphDist_self hw hG _⟩⟩
    have z1 := metricGraphDist_reversePoint_self hw hG (d₀, s)
    have z2 := metricGraphDist_eq_zero_of_coe_eq hw hG d₀.symm
      (u := unitInterval.symm s) (u' := 0) (by rw [unitInterval.coe_symm_eq, h1]; simp)
    have t := metricGraphDist_triangle hw hG (d₀, s) (reversePoint (d₀, s)) (d₀.symm, 0)
    show metricGraphDist G w (d₀, s) (d₀.symm, 0) = 0
    have : metricGraphDist G w (reversePoint (d₀, s)) (d₀.symm, 0) = 0 := z2
    linarith [metricGraphDist_nonneg hw hG (d₀, s) (d₀.symm, 0)]
  · exact ⟨Option V, inferInstance, edgeSubdivision G d₀.fst d₀.snd,
      edgeSubdivisionWeight w d₀.fst d₀.snd s, edgeSubdivision_weight_pos hw d₀ h0 h1,
      edgeSubdivision_connected hG d₀, edgeSubdivision_cycle_length hw hC d₀ s,
      embedPoint d₀ h0 h1, embedPoint_isometry hw hG d₀ h0 h1, embedPoint_inserted hw hG d₀ h0 h1,
      fun d => (embedPoint_vertex hw hG d₀ h0 h1 d).imp fun _ he => he.2⟩

theorem exists_subdivision_vertices : ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ), (IsEdgeWeight G w) → G.Connected →
    (∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c) →
    ∀ p : Fin k → G.Dart × unitInterval,
    ∃ (V' : Type) (_ : Fintype V') (G' : SimpleGraph V') (w' : V' → V' → ℝ),
      IsEdgeWeight G' w' ∧ G'.Connected ∧
      (∀ v (c : G'.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w' c) ∧
      ∃ Ψ : G.Dart × unitInterval → G'.Dart × unitInterval,
        (∀ a b, metricGraphDist G' w' (Ψ a) (Ψ b) = metricGraphDist G w a b) ∧
        (∀ i, ∃ e : G'.Dart, metricGraphDist G' w' (Ψ (p i)) (e, 0) = 0) ∧
        ∀ d : G.Dart, ∃ e : G'.Dart, metricGraphDist G' w' (Ψ (d, 0)) (e, 0) = 0
  | 0, V, _, G, w, hw, hG, hC, _ =>
    ⟨V, inferInstance, G, w, hw, hG, hC, id, fun _ _ => rfl, fun i => i.elim0,
      fun d => ⟨d, metricGraphDist_self hw hG _⟩⟩
  | k + 1, V, _, G, w, hw, hG, hC, p => by
    obtain ⟨V₁, _, G₁, w₁, hw₁, hG₁, hC₁, Ψ₁, hΨ₁, ⟨e₀, he₀⟩, hv₁⟩ :=
      exists_subdivision_vertex hw hG hC (p 0)
    obtain ⟨V₂, _, G₂, w₂, hw₂, hG₂, hC₂, Ψ₂, hΨ₂, hp₂, hv₂⟩ :=
      exists_subdivision_vertices k V₁ G₁ w₁ hw₁ hG₁ hC₁ fun i => Ψ₁ (p i.succ)
    have hmove : ∀ (a : G.Dart × unitInterval) (e : G₁.Dart),
        metricGraphDist G₁ w₁ (Ψ₁ a) (e, 0) = 0 →
          ∃ e' : G₂.Dart, metricGraphDist G₂ w₂ (Ψ₂ (Ψ₁ a)) (e', 0) = 0 := by
      intro a e he
      obtain ⟨e', he'⟩ := hv₂ e
      refine ⟨e', ?_⟩
      have t := metricGraphDist_triangle hw₂ hG₂ (Ψ₂ (Ψ₁ a)) (Ψ₂ (e, 0)) (e', 0)
      rw [hΨ₂, he, he'] at t
      linarith [metricGraphDist_nonneg hw₂ hG₂ (Ψ₂ (Ψ₁ a)) (e', 0)]
    refine ⟨V₂, inferInstance, G₂, w₂, hw₂, hG₂, hC₂, Ψ₂ ∘ Ψ₁, fun a b => ?_, fun i => ?_,
      fun d => ?_⟩
    · show metricGraphDist G₂ w₂ (Ψ₂ (Ψ₁ a)) (Ψ₂ (Ψ₁ b)) = _
      rw [hΨ₂, hΨ₁]
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hmove (p 0) e₀ he₀
      · exact hp₂ j
    · obtain ⟨e, he⟩ := hv₁ d
      exact hmove (d, 0) e he

theorem tripod_of_points {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c)
    {o p₁ p₂ x : G.Dart × unitInterval}
    (hx : metricGraphDist G w p₁ x + metricGraphDist G w x p₂ = metricGraphDist G w p₁ p₂)
    (hper : metricGraphDist G w o p₁ + metricGraphDist G w o p₂ + metricGraphDist G w p₁ p₂ <
      2 * Real.pi) :
    metricGraphDist G w o x + metricGraphDist G w x p₁ ≤ metricGraphDist G w o p₁ ∨
      metricGraphDist G w o x + metricGraphDist G w x p₂ ≤ metricGraphDist G w o p₂ := by
  obtain ⟨V', _, G', w', hw', hG', hC', Ψ, hΨ, hp, -⟩ :=
    exists_subdivision_vertices 4 V G w hw hG hC ![o, p₁, p₂, x]
  choose e he using hp
  have hδ : ∀ i j, metricGraphDist G w (![o, p₁, p₂, x] i) (![o, p₁, p₂, x] j) =
      weightedDist G' w' (e i).fst (e j).fst := by
    intro i j
    rw [← hΨ, dist_congr_of_zero (metricGraphDist_comm hw' hG')
      (metricGraphDist_triangle hw' hG') (he i) (he j), metricGraphDist_vertex hw' hG']
  have h01 : metricGraphDist G w o p₁ = weightedDist G' w' (e 0).fst (e 1).fst := hδ 0 1
  have h02 : metricGraphDist G w o p₂ = weightedDist G' w' (e 0).fst (e 2).fst := hδ 0 2
  have h03 : metricGraphDist G w o x = weightedDist G' w' (e 0).fst (e 3).fst := hδ 0 3
  have h12 : metricGraphDist G w p₁ p₂ = weightedDist G' w' (e 1).fst (e 2).fst := hδ 1 2
  have h13 : metricGraphDist G w p₁ x = weightedDist G' w' (e 1).fst (e 3).fst := hδ 1 3
  have h31 : metricGraphDist G w x p₁ = weightedDist G' w' (e 3).fst (e 1).fst := hδ 3 1
  have h32 : metricGraphDist G w x p₂ = weightedDist G' w' (e 3).fst (e 2).fst := hδ 3 2
  rw [h13, h32, h12] at hx
  rw [h01, h02, h12] at hper
  rw [h01, h02, h03, h31, h32]
  exact tripod_of_vertices hw' hG' hC' hx hper

end B0082
