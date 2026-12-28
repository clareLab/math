module

public import B0175.Entropy.MarkerComparison

@[expose] public section

namespace B0175

open MeasureTheory

section Cylinders

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (J : ℕ)

def goodData {W : Finset Γ} (x : PatternData p M j Λ d J W) : Prop :=
  ∀ w : W, (x.1 (blockOf M w) + psiResidue ψ j (cosetOffset M w)).val % (p ^ 2) ^ J ≠ 0

omit [Fintype Λ] in
theorem goodData_haarData_iff (hJ : J ≤ j) {W : Finset Γ}
    {q : MarkerParameters p Γ Λ (Fin d → ZMod p)} (hq : q ∈ markerParameterSubgroup M L Y) :
    goodData ψ j J (haarData M j J (W := W) q + haarOffset ψ j J) ↔
      ∀ w : W, phaseResidue p J (q.1 w + basePhase ψ w) ≠ 0 := by
  refine forall_congr' fun w => ?_
  rw [← toZModPow_markerPhase ψ j J hq w, ← phaseResidue_mod hJ]
  rfl

theorem haarOffset_mem_patternImage {W : Finset Γ}
    (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ) :
    haarOffset ψ j J (W := W) (Λ := Λ) (d := d) ∈ patternImage M j J L Y W := by
  refine (mem_patternImage_iff j J).mpr fun i κ => ?_
  rw [← image_coinduced_eq_cosetPatterns W (hY i κ)]
  exact ⟨0, fun g => zero_mem _, rfl⟩

theorem haarData_add_haarOffset_mem {W : Finset Γ}
    (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)
    {q : MarkerParameters p Γ Λ (Fin d → ZMod p)} (hq : q ∈ markerParameterSubgroup M L Y) :
    haarData M j J (W := W) q + haarOffset ψ j J ∈ patternImage M j J L Y W := by
  have h0 := haarOffset_mem_patternImage ψ j J (W := W) hY
  rw [← Finset.mem_coe, ← image_haarData j J hY] at h0 ⊢
  obtain ⟨q₀, hq₀, he⟩ := h0
  exact ⟨q + q₀, add_mem hq hq₀, by rw [map_add, he]⟩

theorem measurableSet_haarData_preimage [Countable Γ] {W : Finset Γ}
    (x : PatternData p M j Λ d J W) :
    MeasurableSet ((haarData M j J (W := W) (Λ := Λ) (d := d)) ⁻¹' {x}) := by
  have e : (haarData M j J (W := W) (Λ := Λ) (d := d)) ⁻¹' {x} =
      (⋂ c : windowBlocks M W, (fun q : MarkerParameters p Γ Λ (Fin d → ZMod p) =>
        phaseResidue p j (q.1 (c : Γ ⧸ M).out)) ⁻¹' {(x.1 c).val}) ∩
      ⋂ w : W, ⋂ i : Λ, ⋂ κ : classesBelow (p := p) J,
        (fun q : MarkerParameters p Γ Λ (Fin d → ZMod p) => q.2 i κ w) ⁻¹' {x.2 w i κ} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      rw [← h]
      exact ⟨fun c => rfl, fun w i κ => rfl⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext (funext fun c => ZMod.val_injective _ (h1 c)) ?_
      funext w i κ
      exact h2 w i κ
  rw [e]
  refine (MeasurableSet.iInter fun c => ?_).inter
    (MeasurableSet.iInter fun w => MeasurableSet.iInter fun i => MeasurableSet.iInter fun κ => ?_)
  · exact ((continuous_phaseResidue j).measurable.comp ((measurable_pi_apply _).comp
      measurable_fst)) (measurableSet_singleton _)
  · exact ((measurable_pi_apply (w : Γ)).comp ((measurable_pi_apply (κ : MarkerClass p)).comp
      ((measurable_pi_apply i).comp measurable_snd))) (measurableSet_singleton _)

end Cylinders

end B0175
