module

public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k k' : ℕ}

def relabel (r : Fin k → Fin k') (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (l : Fin k') :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ (i : Fin k) (_ : r i = l), A i

theorem mem_relabel {r : Fin k → Fin k'} {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {l : Fin k'} {x : EuclideanSpace ℝ (Fin n)} : x ∈ relabel r A l ↔ ∃ i, r i = l ∧ x ∈ A i := by
  simp [relabel]

theorem isPartition_relabel {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (r : Fin k → Fin k') : IsPartition (relabel r A) := by
  refine ⟨fun l ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hA.1 i, ?_⟩
  filter_upwards [hA.2] with x hx
  obtain ⟨i, hi, hu⟩ := hx
  refine ⟨r i, mem_relabel.2 ⟨i, rfl, hi⟩, fun l hl ↦ ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_relabel.1 hl
  rw [← hj, hu j hxj]

theorem moment_relabel {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (r : Fin k → Fin k') (l : Fin k') :
    moment (relabel r A l) = ∑ i ∈ Finset.univ.filter (fun i ↦ r i = l), moment (A i) := by
  have hR : MeasurableSet (relabel r A l) := (isPartition_relabel hA r).1 l
  rw [moment, ← integral_indicator hR, ← sum_setIntegral hA
    (integrable_id_stdGaussian.indicator hR), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [moment]
    refine setIntegral_congr_fun (hA.1 i) fun x hx ↦ ?_
    rw [indicator_of_mem (mem_relabel.2 ⟨i, h, hx⟩)]
  · refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hA.2] with x hx hxi
    obtain ⟨m, -, hu⟩ := hx
    refine indicator_of_notMem (fun hxl ↦ ?_) _
    obtain ⟨j, hj, hxj⟩ := mem_relabel.1 hxl
    have : j = i := (hu j hxj).trans (hu i hxi).symm
    exact h (this ▸ hj)

end B0172
