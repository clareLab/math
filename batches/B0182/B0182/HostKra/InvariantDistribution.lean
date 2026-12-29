module

public import B0182.HostKra.CornerEquivariance

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Γ X Y Ω : Type*} [AddCommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Ω] [StandardBorelSpace Y] [Nonempty Y] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {ν : Measure Ω} [IsProbabilityMeasure ν] {p : Ω → X} {q : Ω → Y}

theorem condDistrib_vadd_of_measurePreserving (hp : Measurable p) (hq : Measurable q)
    (γ : Γ) {S : Ω → Ω} (hs : MeasurePreserving S ν ν)
    (hs₁ : ∀ a, p (S a) = γ +ᵥ p a) (hs₂ : ∀ a, q (S a) = q a) :
    ∀ᵐ x ∂ν.map p, condDistrib q p ν (γ +ᵥ x) = condDistrib q p ν x := by
  let T := fun x : X => γ +ᵥ x
  have ht : Measurable T := measurable_const_vadd _
  have h₁ := condDistrib_comap_of_leftInverse (ν := ν) hp hq ht
    (measurable_const_vadd (-γ)) (fun x => neg_vadd_vadd γ x)
  have h₂ := condDistrib_map (ν := ν) (f := S) hp.aemeasurable hq.aemeasurable
    hs.measurable.aemeasurable
  have transport (ρ : Measure Ω) [IsFiniteMeasure ρ] (h : ρ = ν) :
      condDistrib q p ρ = condDistrib q p ν := by
    subst ρ
    rfl
  have he : p ∘ S = T ∘ p := funext hs₁
  rw [transport _ hs.map_eq, he, show q ∘ S = q from funext hs₂,
    ← Measure.map_map ht hp] at h₂
  filter_upwards [h₁, ae_of_ae_map ht.aemeasurable h₂] with x hx hx'
  exact hx'.trans hx.symm

theorem condDistrib_apply_eq_of_measurePreserving (hp : Measurable p) (hq : Measurable q)
    (herg : Statements.IsErgodicAction Γ (ν.map p))
    (h : ∀ γ : Γ, ∃ S, MeasurePreserving S ν ν ∧
      (∀ a, p (S a) = γ +ᵥ p a) ∧ ∀ a, q (S a) = q a)
    {s : Set Y} (hs : MeasurableSet s) :
    ∀ᵐ x ∂ν.map p, condDistrib q p ν x s = ν.map q s := by
  let κ := condDistrib q p ν
  have : IsProbabilityMeasure (ν.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have key : ∀ U : Set ℝ≥0∞, MeasurableSet U →
      (∀ᵐ x ∂ν.map p, κ x s ∈ U) ∨ ∀ᵐ x ∂ν.map p, κ x s ∉ U := by
    intro U hU
    let A := (fun x => κ x s) ⁻¹' U
    have hm : MeasurableSet A := Kernel.measurable_coe κ hs hU
    have hi : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' A =ᵐ[ν.map p] A := by
      intro γ
      obtain ⟨S, hS, h₁, h₂⟩ := h γ
      filter_upwards [condDistrib_vadd_of_measurePreserving hp hq γ hS h₁ h₂] with x hx
      change condDistrib q p ν (γ +ᵥ x) s ∈ U ↔ condDistrib q p ν x s ∈ U
      rw [hx]
    rcases herg _ hm hi with h₀ | h₁
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h₀)
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with x hx
      exact not_not.mp hx
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating MeasurableSet key
  have e : ν.map q s = c := by
    rw [← condDistrib_comp_map hp.aemeasurable hq.aemeasurable, Measure.bind_apply hs
      (Kernel.aemeasurable _), lintegral_congr_ae hc]
    simp
  rw [e]
  exact hc

end B0182
