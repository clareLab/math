module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace B0116

open MeasureTheory Finset

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem preimage_word_eq (f : Ω → A) (z : Fin N → A) :
    (fun ω : Fin N → Ω => fun i => f (ω i)) ⁻¹' {z} = Set.univ.pi fun i => f ⁻¹' {z i} := by
  ext ω
  simp [funext_iff]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_word {f : Ω → A} (hf : Measurable f) :
    Measurable fun ω : Fin N → Ω => fun i => f (ω i) :=
  measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measureReal_word {f : Ω → A} (_hf : Measurable f) (z : Fin N → A) :
    (Measure.pi fun _ : Fin N => μ).real ((fun ω : Fin N → Ω => fun i => f (ω i)) ⁻¹' {z}) =
      ∏ i, μ.real (f ⁻¹' {z i}) := by
  rw [preimage_word_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [measureReal_def]

theorem integral_pi_word {f : Ω → A} (hf : Measurable f) (G : (Fin N → A) → ℝ) :
    ∫ ω, G (fun i => f (ω i)) ∂(Measure.pi fun _ : Fin N => μ) =
      ∑ z, (∏ i, μ.real (f ⁻¹' {z i})) * G z := by
  have hV := measurable_word (N := N) hf
  rw [← integral_map hV.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun z _ => ?_
  rw [map_measureReal_apply hV (measurableSet_singleton z), measureReal_word μ hf z, smul_eq_mul]

theorem sum_measureReal_fiber {f : Ω → A} (hf : Measurable f) :
    ∑ a, μ.real (f ⁻¹' {a}) = 1 := by
  rw [sum_measureReal_preimage_singleton univ fun a _ => hf (measurableSet_singleton a)]
  simp

end

end B0116
