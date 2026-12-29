module

public import B0182.Coupling.SetLattice

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

section Map

variable {Ω Ω' : Type*} {m m' m₁ m₂ : MeasurableSpace Ω'} {mΩ : MeasurableSpace Ω}
  {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  [IsFiniteMeasure μ] {π : Ω → Ω'}

theorem condExp_comp_comap_ae_eq (hπ : Measurable π) (hm : m ≤ mΩ')
    {f : Ω' → ℝ} (hf : Integrable f (μ.map π)) :
    μ[f ∘ π | m.comap π] =ᵐ[μ] (μ.map π)[f | m] ∘ π := by
  have hm' : m.comap π ≤ mΩ := (comap_mono hm).trans hπ.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' (hf.comp_measurable hπ)
    (fun s _ _ => (integrable_condExp.comp_measurable hπ).integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable π)).aestronglyMeasurable).symm
  obtain ⟨s', hs', rfl⟩ := hs
  have hs'm : MeasurableSet[mΩ'] s' := hm s' hs'
  show ∫ x in π ⁻¹' s', ((μ.map π)[f | m]) (π x) ∂μ = ∫ x in π ⁻¹' s', f (π x) ∂μ
  rw [← setIntegral_map hs'm (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
    hπ.aemeasurable, ← setIntegral_map hs'm hf.aestronglyMeasurable hπ.aemeasurable]
  exact setIntegral_condExp hm hf hs'

theorem indicator_preimage_one (s : Set Ω') :
    (π ⁻¹' s).indicator (fun _ => (1 : ℝ)) = s.indicator (fun _ => (1 : ℝ)) ∘ π := by
  funext x
  by_cases hx : π x ∈ s <;> simp [hx]

variable [StandardBorelSpace Ω] [StandardBorelSpace Ω']

theorem condIndep_comap_iff (hπ : Measurable π)
    (hm' : m' ≤ mΩ') (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ') :
    CondIndep (m'.comap π) (m₁.comap π) (m₂.comap π) ((comap_mono hm').trans hπ.comap_le) μ ↔
      CondIndep m' m₁ m₂ hm' (μ.map π) := by
  rw [condIndep_iff _ _ _ _ ((comap_mono hm₁).trans hπ.comap_le)
    ((comap_mono hm₂).trans hπ.comap_le), condIndep_iff _ _ _ _ hm₁ hm₂]
  have key : ∀ s, MeasurableSet[mΩ'] s →
      μ⟦π ⁻¹' s | m'.comap π⟧ =ᵐ[μ] (μ.map π)⟦s | m'⟧ ∘ π := fun s hs => by
    rw [indicator_preimage_one]
    exact condExp_comp_comap_ae_eq hπ hm' ((integrable_const 1).indicator hs)
  have hmeas : ∀ s : Set Ω', Measurable ((μ.map π)⟦s | m'⟧) := fun s =>
    stronglyMeasurable_condExp.measurable.mono hm' le_rfl
  have hprod : ∀ s1 s2 : Set Ω',
      Measurable ((μ.map π)⟦s1 | m'⟧ * (μ.map π)⟦s2 | m'⟧) := fun s1 s2 =>
    (hmeas s1).mul (hmeas s2)
  constructor
  · intro h s1 s2 hs1 hs2
    have h' := h (π ⁻¹' s1) (π ⁻¹' s2) ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
    have k12 := key (s1 ∩ s2) ((hm₁ _ hs1).inter (hm₂ _ hs2))
    rw [Set.preimage_inter] at k12
    refine (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun (hmeas _)
      (hprod s1 s2))).2 ?_
    filter_upwards [k12, key s1 (hm₁ _ hs1), key s2 (hm₂ _ hs2), h'] with x a b c d
    simp only [Function.comp_apply, Pi.mul_apply] at a b c d ⊢
    rw [← a, d, b, c]
  · intro h t1 t2 ht1 ht2
    obtain ⟨s1, hs1, rfl⟩ := ht1
    obtain ⟨s2, hs2, rfl⟩ := ht2
    have h' := (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun (hmeas _)
      (hprod s1 s2))).1 (h s1 s2 hs1 hs2)
    have k12 := key (s1 ∩ s2) ((hm₁ _ hs1).inter (hm₂ _ hs2))
    rw [Set.preimage_inter] at k12
    filter_upwards [k12, key s1 (hm₁ _ hs1), key s2 (hm₂ _ hs2), h'] with x a b c d
    simp only [Function.comp_apply, Pi.mul_apply] at a b c d ⊢
    rw [a, d, b, c]

end Map

theorem condIndep_congr_three {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m' n' m₁ n₁ m₂ n₂ : MeasurableSpace Ω}
    (e' : m' = n') (e₁ : m₁ = n₁) (e₂ : m₂ = n₂) (hm' : m' ≤ mΩ) (hn' : n' ≤ mΩ)
    (h : CondIndep m' m₁ m₂ hm' μ) : CondIndep n' n₁ n₂ hn' μ := by
  subst e' e₁ e₂
  exact h

section Coordinates

variable {S S' Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem comap_coordinateSigma (Φ : S' → S) (V : Set S') :
    (coordinateSigma (Ω := Ω) V).comap (fun c : S → Ω => c ∘ Φ) = coordinateSigma (Φ '' V) := by
  simp only [coordinateSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rw [iSup_image]
  rfl

theorem measurable_comp_right (Φ : S' → S) : Measurable fun c : S → Ω => c ∘ Φ :=
  Measurable.of_eval fun v => measurable_pi_apply (Φ v)

variable [Countable S] [Countable S'] [StandardBorelSpace Ω] {μ : Measure (S → Ω)}
  [IsFiniteMeasure μ]

theorem condIndepIndexSets_image_iff {Φ : S' → S} (hΦ : Function.Injective Φ)
    {V₁ V₂ : Set S'} :
    CondIndepIndexSets μ (Φ '' V₁) (Φ '' V₂) ↔
      CondIndepIndexSets (μ.map fun c : S → Ω => c ∘ Φ) V₁ V₂ := by
  have e' : coordinateSigma (Ω := Ω) (Φ '' V₁ ∩ Φ '' V₂) =
      (coordinateSigma (V₁ ∩ V₂)).comap fun c : S → Ω => c ∘ Φ := by
    rw [comap_coordinateSigma, Set.image_inter hΦ]
  have e₁ := (comap_coordinateSigma (Ω := Ω) Φ V₁).symm
  have e₂ := (comap_coordinateSigma (Ω := Ω) Φ V₂).symm
  have hiff := condIndep_comap_iff (μ := μ) (measurable_comp_right (Ω := Ω) Φ)
    (coordinateSigma_le (V₁ ∩ V₂)) (coordinateSigma_le V₁) (coordinateSigma_le V₂)
  constructor
  · intro h
    exact hiff.1 (condIndep_congr_three e' e₁ e₂ _ _ h)
  · intro h
    exact condIndep_congr_three e'.symm e₁.symm e₂.symm _ _ (hiff.2 h)

theorem condIndepIndexSets_of_measure_eq {ν : Measure (S → Ω)} [IsFiniteMeasure ν]
    {T₁ T₂ : Set S} (h : ν = μ) (hc : CondIndepIndexSets μ T₁ T₂) :
    CondIndepIndexSets ν T₁ T₂ := by
  subst h
  exact hc

end Coordinates

end B0182
