module

public import B0135.Entropy.Patterns

@[expose] public section

namespace B0135

open MeasureTheory

instance {X : Type*} [MeasurableSpace X] (α : FinitePartition X) : MeasurableSpace α.ι := ⊤

instance {X : Type*} [MeasurableSpace X] (α : FinitePartition X) : MeasurableSingletonClass α.ι :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

def partitionName (α : FinitePartition X) (x : X) : Γ → α.ι := fun s => α.cell (s⁻¹ • x)

theorem partCode_eq (α : FinitePartition X) (W : Finset Γ) (x : X) :
    partCode α.cell W x = restrictPattern W (partitionName α x) :=
  rfl

theorem measurable_cell (α : FinitePartition X) : Measurable α.cell :=
  measurable_to_countable' fun i => α.measurable i

theorem measurable_partitionName (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (α : FinitePartition X) :
    Measurable (partitionName (Γ := Γ) α) :=
  measurable_pi_iff.2 fun s => (measurable_cell α).comp (hact s⁻¹)

theorem partitionName_smul (α : FinitePartition X) (h : Γ) (x : X) :
    partitionName α (h • x) = shift h (partitionName α x) := by
  funext s
  simp only [partitionName, shift, mul_inv_rev, inv_inv, mul_smul]

theorem measure_partCode_preimage (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) (α : FinitePartition X) (W : Finset Γ) (c : W → α.ι) :
    μ (partCode α.cell W ⁻¹' {c}) = μ.map (partitionName α) (cylinder W c) := by
  rw [Measure.map_apply (measurable_partitionName hact α) (measurableSet_cylinder W c)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_cylinder_iff, partCode_eq]

theorem measure_cylinder_eq_zero_of_not_mem_range (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) (α : FinitePartition X) (W : Finset Γ) (c : W → α.ι)
    (hc : c ∉ Set.range (partCode α.cell W)) : μ.map (partitionName α) (cylinder W c) = 0 := by
  rw [← measure_partCode_preimage hact]
  have : partCode α.cell W ⁻¹' {c} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => hc ⟨x, hx⟩
  rw [this, measure_empty]

theorem isShiftInvariant_map_partitionName (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) (hμ : ∀ g : Γ, μ.map (g • ·) = μ) (α : FinitePartition X) :
    IsShiftInvariant (μ.map (partitionName (Γ := Γ) α)) := by
  intro h
  rw [Measure.map_map (measurable_shift h) (measurable_partitionName hact α)]
  have : shift h ∘ partitionName α = partitionName α ∘ (h • · : X → X) := by
    funext x
    exact (partitionName_smul α h x).symm
  rw [this, ← Measure.map_map (measurable_partitionName hact α) (hact h), hμ h]

theorem nonempty_of_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ] :
    Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := measure_univ (μ := μ)
  rw [Measure.eq_zero_of_isEmpty μ, FunLike.coe_zero, Pi.zero_apply] at this
  exact zero_ne_one this

end B0135
