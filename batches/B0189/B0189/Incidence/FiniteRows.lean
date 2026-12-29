module

public import B0189.Incidence.MeasurementRow

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Statements Matrix PlaneConfiguration
open scoped ComplexOrder Classical

def excess (s : Finset MeasurementRow) : ℕ := ∑ t ∈ s, (t.n - 1)

theorem excess_union_le (s u : Finset MeasurementRow) :
    excess (s ∪ u) ≤ excess s + excess u := by
  unfold excess
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

theorem excess_image_le {I : Type} (s : Finset I) (t : I → MeasurementRow) {n : ℕ}
    (h : ∀ i ∈ s, (t i).n ≤ n + 1) : excess (s.image t) ≤ s.card * n := by
  calc
    _ ≤ ∑ _ ∈ s.image t, n := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have := h i hi
      omega
    _ = (s.image t).card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ Finset.card_image_le

theorem separation_of_finite_rows (s : Finset MeasurementRow)
    (x : MeasurementRow) (hx : x ∈ s) (h4 : x.FourOutcomes)
    (hp : ∀ v ∈ s, v ≠ x → v.Projective)
    (axis : Fin 5 → MeasurementRow) (ha : ∀ i, axis i ∈ s) (idx : ∀ i, Fin (axis i).n)
    (ho : ∀ i j, i ≠ j → (axis i).X (idx i) ⬝ᵥ (axis j).Y (idx j) = 0)
    {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : Configuration c J) (u : ι → MeasurementRow) (hu : ∀ i, u i ∈ s)
    (hd : ∀ i j, D i j → (u i).Disjoint (u j)) (hi : s.card ≤ 9630)
    (hl : excess s ≤ 17864) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  let t : s → MeasurementRow := Subtype.val
  let a : Family t := {
    axis := fun i => ⟨⟨axis i, ha i⟩, idx i⟩
    off := ho
    exceptional := ⟨x, hx⟩
    projective := fun v h => hp _ v.property (fun e => h (Subtype.ext e))
    four := h4 }
  refine a.separation b (fun i => ⟨u i, hu i⟩) hd (by simpa using hi) ?_
  change ∑ v ∈ s.attach, (v.val.n - 1) ≤ 17864
  rw [Finset.sum_attach s (fun v => v.n - 1)]
  exact hl

end B0189.Incidence.MeasurementRow

end
