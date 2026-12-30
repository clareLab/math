module

public import B0191.Hyperlinear.ResolventCuts

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {c : ℝ} {L : List (ComplexMatrix d)}

def spectralCut (s : ℝ) (X : ComplexMatrix d) : ComplexMatrix d :=
  cfc ((Set.Ici s).indicator 1) X

theorem exists_common_threshold (S : Finset G) (U : G → UnitaryMatrix d)
    (h : ∀ X ∈ L, X.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s ∈ Set.Ioc γ (2 * γ),
      (L.map fun x => commutatorEnergy S U (spectralCut s x)).sum ≤
      Real.sqrt ((L.map normalizedTrace).sum / (2 * γ) *
        (L.map (commutatorEnergy S U)).sum) / γ := by
  obtain ⟨s, hs, ht⟩ := Spectral.exists_sum_commutatorEnergy_cfc_indicator_le
    (u := fun g : S => (U g).val) (fun g => (U g).property)
    (x := L.get) (fun i => h _ (List.get_mem L i)) hγ (by linarith : γ < 2 * γ)
  have he (f : ComplexMatrix d → ℝ) : (∑ i, f (L.get i)) = (L.map f).sum := by
    rw [← Fin.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have hn : (∑ i, (L.get i).trace.re) / d = (L.map normalizedTrace).sum := by
    rw [Finset.sum_div, ← he]
    rfl
  simp only [← commutatorEnergy_eq, Fintype.card_fin, hn, show 2 * γ - γ = γ by ring] at ht
  rw [he (commutatorEnergy S U), he (fun x => commutatorEnergy S U
    (cfc ((Set.Ici s).indicator 1) x))] at ht
  exact ⟨s, hs, ht⟩

theorem exists_resolvent_cuts (S : Finset G) (U : G → UnitaryMatrix d)
    (hd : 0 < d) (hc : 0 ≤ c) (h : IsProjectionList L) {γ : ℝ} (hγ : 0 < γ) :
    let D := resolventDifferences c 0 L
    ∃ s ∈ Set.Ioc γ (2 * γ),
      let Q := D.map (spectralCut s)
      IsProjectionList Q ∧ Q.length = L.length ∧
        (∀ i (hi : i < Q.length) (hj : i < L.length), Q[i].rank ≤ L[i].rank) ∧
        (Q.map (commutatorEnergy S U)).sum ≤
          Real.sqrt (c / γ * (L.map (commutatorEnergy S U)).sum) / γ := by
  let D := resolventDifferences c 0 L
  let E := commutatorEnergy S U
  have hp := posSemidef_resolventDifferences Matrix.PosSemidef.zero hc h
  obtain ⟨s, hs, ht⟩ := exists_common_threshold S U hp hγ
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact Spectral.cut_projection _ _
  · rw [List.length_map, length_resolventDifferences]
  · intro i hi hj
    rw [List.getElem_map]
    exact (rank_cut_le (hp _ (List.getElem_mem ..)).1 (hγ.trans hs.1)).trans
      (rank_resolventDifferences Matrix.PosSemidef.zero hc h i hj)
  · rw [List.map_map]
    refine ht.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hγ.le)
    have h₀ : 0 ≤ (D.map E).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact commutatorEnergy_nonneg _ _ _
    have ht' := div_le_div_of_nonneg_right (sum_normalizedTrace_resolventDifferences hd hc h)
      (by positivity : 0 ≤ 2 * γ)
    refine (mul_le_mul ht' (energy_resolventDifferences S U hc h) h₀ (by positivity)).trans_eq ?_
    ring

end

end B0191
