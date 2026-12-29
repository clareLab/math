module

public import B0182.HostKra.InvariantRectangle
public import B0182.Coupling.Support

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ Ω Z : Type*} [AddGroup Γ] [Countable Γ] [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [AddAction Γ Ω] [MeasurableConstVAdd Γ Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Ω μ]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [AddAction Γ Z] {π : Ω → Z}

theorem support_map_relativeProduct (hπ : Measurable π)
    (he : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x)
    (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z) :
    ((relativeProduct μ (invariantSigma_le Γ mΩ)).map (Prod.map π π)).support =
      closure {q : Z × Z | q.1 ∈ (μ.map π).support ∧ ∃ γ : Γ, γ +ᵥ q.1 = q.2} := by
  let ρ := (relativeProduct μ (invariantSigma_le Γ mΩ)).map (Prod.map π π)
  have hz (U V : Set Z) (hu : IsOpen U) (hv : IsOpen V) :
      ρ (U ×ˢ V) = 0 ↔ ∀ γ : Γ, μ ((π ⁻¹' U) ∩ (γ +ᵥ ·) ⁻¹' (π ⁻¹' V)) = 0 := by
    unfold ρ
    rw [Measure.map_apply (hπ.prodMap hπ) (hu.measurableSet.prod hv.measurableSet)]
    exact relativeProduct_prod_eq_zero_iff μ Γ (hπ hu.measurableSet) (hπ hv.measurableSet)
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ Measure.isClosed_support)
  · intro q hq
    rw [mem_closure_iff]
    intro W hW hw
    obtain ⟨U, V, hu, hv, hqu, hqv, huv⟩ := isOpen_prod_iff.1 hW q.1 q.2 hw
    have hpos : ρ (U ×ˢ V) ≠ 0 :=
      ((Measure.mem_support_iff_forall _).1 hq _ ((hu.prod hv).mem_nhds ⟨hqu, hqv⟩)).ne'
    obtain ⟨γ, hγ⟩ := not_forall.mp (mt (hz U V hu hv).2 hpos)
    by_contra hn
    apply hγ
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have hs : ∀ᵐ x ∂μ, π x ∈ (μ.map π).support :=
      ae_of_ae_map hπ.aemeasurable Measure.support_mem_ae
    filter_upwards [hs, he γ] with x hx hx'
    intro h
    exact hn ⟨(π x, π (γ +ᵥ x)), huv ⟨h.1, h.2⟩, hx, γ, hx'.symm⟩
  · rintro ⟨z, w⟩ ⟨hz', γ, hγ⟩
    change γ +ᵥ z = w at hγ
    subst w
    rw [Measure.support_eq_forall_isOpen]
    intro W hw hW
    obtain ⟨U, V, hu, hv, hzu, hzv, huv⟩ := isOpen_prod_iff.1 hW z (γ +ᵥ z) hw
    have hp : ρ (U ×ˢ V) ≠ 0 := by
      intro h
      have hnull := (hz U V hu hv).1 h γ
      have ho := hu.inter (hv.preimage (hc γ))
      have hp' := (Measure.mem_support_iff_forall z).1 hz' _ (ho.mem_nhds ⟨hzu, hzv⟩)
      rw [Measure.map_apply hπ ho.measurableSet] at hp'
      apply hp'.ne'
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [he γ, measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hn
      intro h'
      apply hn
      exact ⟨h'.1, show π (γ +ᵥ x) ∈ V by rw [hx]; exact h'.2⟩
    exact lt_of_lt_of_le (pos_of_ne_zero hp) (measure_mono huv)

end B0182
