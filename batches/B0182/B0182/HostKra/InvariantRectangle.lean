module

public import B0182.HostKra.CubeSymmetry
public import B0182.HostKra.CubeFormula
public import B0182.HostKra.Ergodicity

@[expose] public section

namespace B0182

open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem relativeProduct_prod_of_measurableSet (hm : m ≤ mΩ)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet[m] t) :
    relativeProduct μ hm (s ×ˢ t) = μ (s ∩ t) := by
  have ht' := hm _ ht
  have hs1 : Measurable (s.indicator (1 : Ω → ℂ)) := measurable_const.indicator hs
  have ht1 : Measurable[m] (t.indicator (1 : Ω → ℂ)) := measurable_const.indicator ht
  have e : ∀ q : Ω × Ω, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q =
      s.indicator 1 q.1 * t.indicator 1 q.2 := fun _ => Set.indicator_prod_one
  have he : (relativeProduct μ hm).real (s ×ˢ t) = μ.real (s ∩ t) := by
    apply Complex.ofReal_injective
    rw [← integral_indicator_one_complex (hs.prod ht'), ← integral_indicator_one_complex
      (hs.inter ht')]
    simp only [e]
    rw [integral_relativeProduct μ hm hs1 (ht1.mono hm le_rfl) (norm_indicator_one_le s)
      (norm_indicator_one_le t), ← integral_mul_condExp_eq hm hs1 (norm_indicator_one_le s),
      condExp_of_stronglyMeasurable hm ht1.stronglyMeasurable
        (integrable_of_bound (ht1.mono hm le_rfl) (norm_indicator_one_le t))]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h, h'])
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 he

variable (Γ : Type*) [AddGroup Γ] [Countable Γ] [AddAction Γ Ω] [MeasurableConstVAdd Γ Ω]
  [VAddInvariantMeasure Γ Ω μ]

theorem relativeProduct_prod_eq_zero_iff {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    relativeProduct μ (invariantSigma_le Γ mΩ) (s ×ˢ t) = 0 ↔
      ∀ γ : Γ, μ (s ∩ (γ +ᵥ ·) ⁻¹' t) = 0 := by
  let T := ⋃ γ : Γ, (γ +ᵥ ·) ⁻¹' t
  have he (x : Ω) : x ∈ T ↔ ∃ γ : Γ, γ +ᵥ x ∈ t := Set.mem_iUnion
  have hm : MeasurableSet[invariantSigma Γ mΩ] T := by
    refine ⟨MeasurableSet.iUnion (fun γ => measurable_const_vadd γ ht), fun γ => ?_⟩
    ext x
    rw [Set.mem_preimage, he, he]
    constructor
    · rintro ⟨δ, h⟩
      exact ⟨δ + γ, by rwa [add_vadd]⟩
    · rintro ⟨δ, h⟩
      exact ⟨δ + -γ, by rwa [← add_vadd, add_assoc, neg_add_cancel, add_zero]⟩
  let ρ := relativeProduct μ (invariantSigma_le Γ mΩ)
  have heq : ρ (s ×ˢ T) = μ (s ∩ T) :=
    relativeProduct_prod_of_measurableSet μ (invariantSigma_le Γ mΩ) hs hm
  constructor
  · intro h γ
    have hz : ρ (s ×ˢ T) = 0 := by
      refine measure_mono_null (t := ⋃ δ : Γ, Prod.map id (δ +ᵥ ·) ⁻¹' (s ×ˢ t)) ?_
        (measure_iUnion_null fun δ => ?_)
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        obtain ⟨δ, hδ⟩ := (he y).1 hy
        exact Set.mem_iUnion.2 ⟨δ, hx, hδ⟩
      · rw [← Measure.map_apply (measurable_id.prodMap (measurable_const_vadd δ)) (hs.prod ht)]
        exact (congrArg (fun ν : Measure (Ω × Ω) => ν (s ×ˢ t))
          (map_prodMap_vadd_right_relativeProduct Γ (ν := μ) δ)).trans h
    rw [heq] at hz
    refine measure_mono_null ?_ hz
    exact fun x hx => ⟨hx.1, (he x).2 ⟨γ, hx.2⟩⟩
  · intro h
    have hz : μ (s ∩ T) = 0 := by
      rw [show s ∩ T = ⋃ γ : Γ, s ∩ (γ +ᵥ ·) ⁻¹' t from Set.inter_iUnion _ _]
      exact measure_iUnion_null h
    rw [← heq] at hz
    refine measure_mono_null ?_ hz
    exact fun q hq => ⟨hq.1, (he q.2).2 ⟨0, by rw [zero_vadd]; exact hq.2⟩⟩

end B0182
