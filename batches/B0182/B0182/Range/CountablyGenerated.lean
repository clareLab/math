module

public import B0182.Range.ErgodicTorsionOne
public import B0182.HostKra.Factor
public import B0182.HostKra.Isomorphism
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace B0182

open MeasureTheory

attribute [local instance] shiftAction

section Coding

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableSpace.CountablyGenerated X]

noncomputable def generatorCoding (x : X) : Γ → ℕ → ℝ := fun γ n =>
  (MeasurableSpace.natGeneratingSequence X n).indicator 1 (γ +ᵥ x)

theorem generatorCoding_vadd (γ : Γ) (x : X) :
    generatorCoding (γ +ᵥ x) = γ +ᵥ generatorCoding (Γ := Γ) x := by
  funext δ n
  change generatorCoding (γ +ᵥ x) δ n = generatorCoding x (δ + γ) n
  simp only [generatorCoding, vadd_vadd]

variable [MeasurableConstVAdd Γ X]

theorem measurable_generatorCoding : Measurable (generatorCoding (Γ := Γ) (X := X)) :=
  measurable_pi_iff.2 fun γ => measurable_pi_iff.2 fun n =>
    (measurable_one.indicator (MeasurableSpace.measurableSet_natGeneratingSequence n)).comp
      (measurable_const_vadd γ)

theorem comap_generatorCoding :
    MeasurableSpace.comap (generatorCoding (Γ := Γ) (X := X)) inferInstance =
      ‹MeasurableSpace X› := by
  refine le_antisymm measurable_generatorCoding.comap_le ?_
  refine le_trans (MeasurableSpace.generateFrom_natGeneratingSequence X).symm.le ?_
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨(fun y : Γ → ℕ → ℝ => y 0 n) ⁻¹' {1},
    ((measurable_pi_apply n).comp (measurable_pi_apply 0)) (measurableSet_singleton 1), ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, generatorCoding, zero_vadd]
  by_cases hx : x ∈ MeasurableSpace.natGeneratingSequence X n <;> simp [hx]

end Coding

section Transfer

variable {Γ X Y : Type*} [AddCommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [AddAction Γ X] [AddAction Γ Y]

theorem isAbramov_of_comap_eq {μ : Measure X} {ν : Measure Y} {π : X → Y} (hπ : Measurable π)
    (hcomap : MeasurableSpace.comap π inferInstance = ‹MeasurableSpace X›)
    (hmap : Measure.map π μ = ν) (hequiv : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x) {k : ℕ}
    (hY : Statements.IsAbramov Γ ν k) : Statements.IsAbramov Γ μ k := by
  intro f hf ε hε
  have hg : StronglyMeasurable[MeasurableSpace.comap π inferInstance]
      (hf.aestronglyMeasurable.mk f) := by
    rw [hcomap]
    exact hf.aestronglyMeasurable.stronglyMeasurable_mk
  obtain ⟨h, hh, hgh⟩ := hg.exists_eq_measurable_comp
  have hfh : f =ᵐ[μ] h ∘ π :=
    hf.aestronglyMeasurable.ae_eq_mk.trans (Filter.EventuallyEq.of_eq hgh)
  have hhL : MemLp h 2 ν := by
    rw [← hmap]
    exact (memLp_map_measure_iff (by rw [hmap]; exact hh.aestronglyMeasurable)
      hπ.aemeasurable).2 (hf.ae_eq hfh)
  obtain ⟨n, c, P, hP, hlt⟩ := hY h hhL ε hε
  refine ⟨n, c, fun i x => P i (π x), fun i => isPolynomial_comp hπ hmap hequiv (hP i), ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun y => h y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) ν :=
    hhL.aestronglyMeasurable.sub
      (measurable_sum_mul_toCircle c fun i => (hP i).1).aestronglyMeasurable
  calc eLpNorm (fun x => f x - ∑ i, c i * (AddCircle.toCircle (P i (π x)) : ℂ)) 2 μ
      = eLpNorm ((fun y => h y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) ∘ π) 2 μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hfh] with x hx
        simp only [Function.comp_apply, hx]
    _ = eLpNorm (fun y => h y - ∑ i, c i * (AddCircle.toCircle (P i y) : ℂ)) 2
          (Measure.map π μ) :=
        (eLpNorm_map_measure (by rw [hmap]; exact hmeas) hπ.aemeasurable).symm
    _ < ENNReal.ofReal ε := by rw [hmap]; exact hlt

end Transfer

section System

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [AddAction Γ X]

omit [Countable Γ] in
theorem measurableConstVAdd_pi_shift (α : Type*) [MeasurableSpace α] :
    MeasurableConstVAdd Γ (Γ → α) :=
  ⟨fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _⟩

theorem isSystem_map_generatorCoding {μ : Measure X}
    (hsys : Statements.IsCountablyGeneratedSystem Γ μ) :
    haveI := hsys.countablyGenerated
    Statements.IsSystem Γ (Measure.map (generatorCoding (Γ := Γ) (X := X)) μ) := by
  have := hsys.countablyGenerated
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have := hsys.vaddInvariantMeasure
  have := measurableConstVAdd_pi_shift (Γ := Γ) (ℕ → ℝ)
  refine ⟨inferInstance, (Measure.isProbabilityMeasure_map_iff
    measurable_generatorCoding.aemeasurable).2 inferInstance,
    this, ?_⟩
  exact vaddInvariantMeasure_map μ _ generatorCoding_vadd measurable_generatorCoding

theorem isAbramov_of_isCountablyGeneratedSystem {μ : Measure X} {k : ℕ}
    (hsys : Statements.IsCountablyGeneratedSystem Γ μ) (herg : Statements.IsErgodicAction Γ μ)
    (hord : Statements.IsOfOrderAtMost Γ μ k)
    (hall : ∀ ν : Measure (Γ → ℕ → ℝ), Statements.IsSystem Γ ν →
      Statements.IsErgodicAction Γ ν → Statements.IsOfOrderAtMost Γ ν k →
        Statements.IsAbramov Γ ν k) :
    Statements.IsAbramov Γ μ k := by
  have := hsys.countablyGenerated
  have := hsys.measurableConstVAdd
  have hs := isSystem_map_generatorCoding hsys
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  have hπ := measurable_generatorCoding (Γ := Γ) (X := X)
  refine isAbramov_of_comap_eq hπ comap_generatorCoding rfl
    (fun γ => Filter.Eventually.of_forall fun x => generatorCoding_vadd γ x) ?_
  exact hall _ hs (isErgodicAction_of_factor hπ rfl generatorCoding_vadd herg)
    (isOfOrderAtMost_of_factor hπ rfl generatorCoding_vadd hord)

end System

end B0182
