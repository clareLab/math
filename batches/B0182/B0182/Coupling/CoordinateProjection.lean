module

public import B0182.Coupling.Transport
public import B0182.HostKra.CubeFaceIndependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

variable {S T X : Type*} [MeasurableSpace X] {μ : Measure (S → X)} {ν : Measure (T → X)}
  [IsFiniteMeasure ν] {a b : S → T}

theorem condExp_comp_coordinateSigma (ha : ν.map (fun x => x ∘ a) = μ)
    (U : Set S) {g : (S → X) → ℝ} (hg : Integrable g μ) :
    ν[g ∘ (fun x => x ∘ a) | coordinateSigma (a '' U)] =ᵐ[ν]
      μ[g | coordinateSigma U] ∘ (fun x => x ∘ a) := by
  subst μ
  rw [← comap_coordinateSigma]
  exact condExp_comp_comap_ae_eq (measurable_comp_right _) (coordinateSigma_le _) hg

theorem aestronglyMeasurable_coordinateSigma_of_comp (ha : ν.map (fun x => x ∘ a) = μ)
    {U : Set S} {g : (S → X) → ℝ} (hg : Measurable g) (hgi : Integrable g μ)
    (h : AEStronglyMeasurable[coordinateSigma (a '' U)] (g ∘ (fun x => x ∘ a)) ν) :
    AEStronglyMeasurable[coordinateSigma U] g μ := by
  subst μ
  let π := fun x : T → X => x ∘ a
  have hp : Measurable π := measurable_comp_right a
  have hg' := hgi.comp_measurable hp
  have h₁ := condExp_of_aestronglyMeasurable' (coordinateSigma_le _) h hg'
  have h₂ := condExp_comp_coordinateSigma (a := a) (ν := ν) rfl U hgi
  refine ⟨(ν.map π)[g | coordinateSigma U], stronglyMeasurable_condExp, ?_⟩
  exact (ae_map_iff hp.aemeasurable (measurableSet_eq_fun hg
    (stronglyMeasurable_condExp.mono (coordinateSigma_le U)).measurable)).2
    (h₁.symm.trans h₂)

theorem comp_eq_of_measurable_coordinateSigma_singleton {o : S} (ho : a o = b o)
    {f : (S → X) → ℝ} (hf : Measurable[coordinateSigma {o}] f) :
    f ∘ (fun x => x ∘ a) = f ∘ (fun x => x ∘ b) := by
  rw [coordinateSigma_singleton] at hf
  funext x
  obtain ⟨U, _, hU⟩ := hf (measurableSet_singleton (f (x ∘ b)))
  have hb : (x ∘ b) ∈ (fun y : S → X => y o) ⁻¹' U := by
    rw [hU]
    exact rfl
  change x (b o) ∈ U at hb
  rw [← ho] at hb
  have ha : (x ∘ a) ∈ (fun y : S → X => y o) ⁻¹' U := hb
  rw [hU] at ha
  exact ha

variable [Countable T] [StandardBorelSpace X]

theorem aestronglyMeasurable_condExp_singleton_of_condIndep
    (ha : ν.map (fun x => x ∘ a) = μ) (hb : ν.map (fun x => x ∘ b) = μ)
    {o : S} {D : Set T} (ho : a o = b o) (hi : Set.range b ∩ Set.range a = {b o})
    (hd : b '' {o}ᶜ ⊆ D) (he : D ∩ Set.range a ⊆ a '' {o}ᶜ)
    (hba : CondIndepIndexSets ν (Set.range b) (Set.range a))
    (hda : CondIndepIndexSets ν D (Set.range a)) {g : (S → X) → ℝ}
    (hg : StronglyMeasurable[coordinateSigma {o}ᶜ] g) (hgi : Integrable g μ) :
    AEStronglyMeasurable[coordinateSigma {o}ᶜ] (μ[g | coordinateSigma {o}]) μ := by
  have hgb : StronglyMeasurable[coordinateSigma (b '' {o}ᶜ)] (g ∘ (fun x => x ∘ b)) := by
    rw [← comap_coordinateSigma]
    exact hg.comp_measurable (comap_measurable _)
  have hgi' : Integrable (g ∘ (fun x => x ∘ b)) ν :=
    (show Integrable g (ν.map (fun x => x ∘ b)) by rwa [hb]).comp_measurable
      (measurable_comp_right _)
  have h₁ := condExp_ae_eq_of_condIndepIndexSets hba
    (hgb.mono (coordinateSigma_mono (Set.image_subset_range _ _))) hgi'
  have h₂ := condExp_ae_eq_of_condIndepIndexSets hda (hgb.mono (coordinateSigma_mono hd)) hgi'
  have h₃ := condExp_comp_coordinateSigma hb {o} hgi
  rw [hi] at h₁
  rw [Set.image_singleton] at h₃
  refine aestronglyMeasurable_coordinateSigma_of_comp ha
    (stronglyMeasurable_condExp.mono (coordinateSigma_le _)).measurable integrable_condExp ?_
  rw [comp_eq_of_measurable_coordinateSigma_singleton ho stronglyMeasurable_condExp.measurable]
  exact ⟨_, stronglyMeasurable_condExp.mono (coordinateSigma_mono he),
    h₃.symm.trans (h₁.symm.trans h₂)⟩

end B0182
