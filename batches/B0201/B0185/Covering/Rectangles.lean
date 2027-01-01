module

public import B0185.Covering.Partition

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal

variable {A B L N X : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype N]
variable [MeasurableSpace X] {P : Table A B}

theorem fiber_sum (μ : Measure X) [IsFiniteMeasure μ] {F : X → L}
    (hf : ∀ i, MeasurableSet (F ⁻¹' {i})) (s : Set X) :
    ∑ i, μ.real (F ⁻¹' {i} ∩ s) = μ.real s := by
  have he := sum_measureReal_preimage_singleton (μ := μ.restrict s) (f := F)
    univ (fun i _ => hf i)
  simp only [measureReal_def, Measure.restrict_apply (hf _), coe_univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at he
  exact he

theorem fiber_law (μ : Measure X) [IsProbabilityMeasure μ] {F : X → L}
    (hf : ∀ i, MeasurableSet (F ⁻¹' {i})) : IsLaw (fun i => μ.real (F ⁻¹' {i})) := by
  refine ⟨fun i => ENNReal.toReal_nonneg, ?_⟩
  simpa using fiber_sum μ hf Set.univ

theorem normalize_table (hP : IsLaw P) (Q : Table A B) (hQ : ∀ z, 0 ≤ Q z)
    (a : ℝ) (ha : ∑ z, Q z = a) :
    ∃ R : Table A B, IsLaw R ∧ ∀ z, a * R z = Q z := by
  by_cases h : a = 0
  · have hz := (sum_eq_zero_iff_of_nonneg fun z _ => hQ z).mp (ha.trans h)
    exact ⟨P, hP, fun z => by rw [h, zero_mul, hz z (mem_univ _)]⟩
  have hp : 0 < a := lt_of_le_of_ne ((sum_nonneg fun z _ => hQ z).trans_eq ha) (Ne.symm h)
  exact ⟨fun z => Q z / a, ⟨fun z => div_nonneg (hQ z) hp.le, by rw [← sum_div, ha, div_self h]⟩,
    fun z => mul_div_cancel₀ _ h⟩

theorem rectangle_kernel (hP : IsLaw P) (ν : A × B → Measure X)
    [∀ z, IsFiniteMeasure (ν z)] {F : X → L} {G : X → N}
    (hf : ∀ i, MeasurableSet (F ⁻¹' {i})) (hg : ∀ j, MeasurableSet (G ⁻¹' {j}))
    {α : L → ℝ} {β : N → ℝ}
    (hind : ∀ i j, (∑ z, ν z).real (F ⁻¹' {i} ∩ G ⁻¹' {j}) = α i * β j) :
    ∃ K : L → N → Table A B, (∀ i j, IsLaw (K i j)) ∧
      (∀ i z, α i * rowTable β K i z = (ν z).real (F ⁻¹' {i})) ∧
      ∀ j z, β j * colTable α K j z = (ν z).real (G ⁻¹' {j}) := by
  have he : ∀ i j, ∑ z, (ν z).real (F ⁻¹' {i} ∩ G ⁻¹' {j}) = α i * β j := by
    intro i j
    rw [← hind i j]
    simp only [measureReal_def, sum_apply, ENNReal.toReal_sum (fun z _ => measure_ne_top (ν z) _)]
  choose K hk hm using fun i j => normalize_table hP _ (fun z => ENNReal.toReal_nonneg) _ (he i j)
  refine ⟨K, hk, ?_, ?_⟩
  · intro i z
    unfold rowTable
    rw [mul_sum, ← fiber_sum (ν z) hg (F ⁻¹' {i})]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hm i j z, Set.inter_comm, measureReal_def]
  · intro j z
    unfold colTable
    rw [mul_sum, ← fiber_sum (ν z) hf (G ⁻¹' {j})]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm (β j), hm i j z, measureReal_def]

end B0185
