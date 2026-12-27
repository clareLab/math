module

public import B0155.Chain.GraphIsomorphism
public import B0155.Small.Path

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

theorem unit_comparison_of_bounds {n : ℕ} (G : SimpleGraph (Fin n)) {C c : ℝ} (hC : 0 < C)
    (hc : 0 < c)
    (hlt : ∀ t : ℝ, 0 ≤ t → worstCaseDistance (generator (interchangeRates n (unitRates G))) t <
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t)
    (hle : ∀ t : ℝ, 0 ≤ t →
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t ≤
        C * Real.exp (-c * t)) :
    (∀ t : ℝ, 0 ≤ t → worstCaseDistance (generator (interchangeRates n (unitRates G))) t <
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      mixingTime (generator (interchangeRates n (unitRates G))) ε ≤
        mixingTime (generator (independentWalksRates n (unitRates G))) ε := by
  refine ⟨hlt, fun ε hε _ => ?_⟩
  obtain ⟨T, hT0, hT⟩ := exists_exp_neg_mul_le (div_pos hε hC) hc
  refine mixingTime_le_mixingTime (isReversibleRates_independentWalks_unitRates n G) hε.le
    (fun t ht => (hlt t ht).le) ⟨T, hT0, (hle T hT0).trans ?_⟩
  calc C * Real.exp (-c * T) ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (hT T le_rfl) hC.le
    _ = ε := by field_simp

theorem no_smaller_unit_counterexample :
    ∀ (n : ℕ), 2 ≤ n → n ≤ 3 → ∀ G : SimpleGraph (Fin n), G.Connected →
      (∀ t : ℝ, 0 ≤ t → worstCaseDistance (generator (interchangeRates n (unitRates G))) t <
        worstCaseDistance (generator (independentWalksRates n (unitRates G))) t) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime (generator (interchangeRates n (unitRates G))) ε ≤
          mixingTime (generator (independentWalksRates n (unitRates G))) ε := by
  intro n h2 h3 G hG
  interval_cases n
  · obtain rfl := eq_top_of_connected_fin_two G hG
    exact unit_comparison_of_bounds ⊤ (C := 1) (c := 2) (by norm_num) (by norm_num)
      (fun t ht => completeTwo_lt ht) fun t ht => by
        simpa using completeTwo_walk_le ht
  · rcases connected_fin_three G hG with rfl | ⟨σ, hσ⟩
    · exact unit_comparison_of_bounds ⊤ (C := 2) (c := 3) (by norm_num) (by norm_num)
        (fun t ht => completeThree_lt ht) fun t ht => completeThree_walk_le ht
    · have h := unit_comparison_of_bounds (pathGraph 3) (C := 62) (c := 1) (by norm_num)
        (by norm_num) (fun t ht => pathThree_lt ht) fun t ht => by
          simpa using pathThree_walk_le ht
      simp only [worstCaseDistance_interchange_relabel 3 σ hσ,
        worstCaseDistance_independentWalks_relabel 3 σ hσ, mixingTime_interchange_relabel 3 σ hσ,
        mixingTime_independentWalks_relabel 3 σ hσ]
      exact h

end

end B0155
