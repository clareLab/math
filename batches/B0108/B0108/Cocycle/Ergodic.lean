module

public import B0108.Statements.Main
public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

@[expose] public section

open MeasureTheory Filter

namespace B0108

open B0039

theorem ae_eq_const_of_ae_invariant {Γ Ω X : Type*} [Group Γ] [MeasurableSpace Ω]
    {μ : Measure Ω} [MulAction Γ Ω] [ErgodicSMul Γ Ω μ] [Nonempty X] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {φ : Ω → X} (hφ : Measurable φ)
    (hinv : ∀ g : Γ, ∀ᵐ x ∂μ, φ (g • x) = φ x) : ∃ c, ∀ᵐ x ∂μ, φ x = c := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae μ) (f := φ)
    MeasurableSet fun U hU => by
      have h := aeconst_of_forall_preimage_smul_ae_eq (G := Γ) (μ := μ)
        (hφ hU).nullMeasurableSet fun g => ((hinv g).mono fun x hx => by
          simp only [Set.mem_preimage, hx]).set_eq
      exact eventuallyEmptyOrUniv_iff.1 h
  exact ⟨c, hc⟩

theorem ae_comp_smul {Γ Ω : Type*} [Group Γ] [MeasurableSpace Ω] {μ : Measure Ω}
    [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ] (g : Γ)
    {p : Ω → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, p (g • x) :=
  (measurePreserving_smul g μ).quasiMeasurePreserving.ae h

end B0108
