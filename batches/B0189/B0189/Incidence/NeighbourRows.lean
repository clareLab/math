module

public import B0189.Incidence.ComplementTransport

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix SignMeasurements PlaneConfiguration
open scoped Classical ComplexOrder

def normalAt (x : Fin 4 × Fin 4 × Fin 4) :=
  if h : x.2.1 ≠ x.2.2 then normal x.1 x.2.1 x.2.2 h else axis 4

def neighbourRows := Finset.univ.image normalAt ∪ Finset.univ.image neighbour

theorem neighbour_bounds : ProjectiveRows neighbourRows 68 4 := by
  have hp (x) : (normalAt x).Projective := by
    unfold normalAt
    split <;> exact fun _ => IsIdempotentElem.one
  have hn (x) : (normalAt x).n ≤ 0 + 1 := by
    unfold normalAt
    split <;> exact le_rfl
  have h := (ProjectiveRows.image normalAt hp hn).union
    (ProjectiveRows.image (n := 1) neighbour neighbour_projective (fun _ => le_rfl))
  simpa [neighbourRows] using h

theorem normal_mem (i j k : Fin 4) (h : j ≠ k) : normal i j k h ∈ neighbourRows := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, by simp [normalAt, h]⟩

variable {s : Finset MeasurementRow} (hs : frameDataRows ⊆ s)
  (hn : neighbourRows ⊆ s) {i j k : Fin 4}

def adjacent (i : Fin 4) : s :=
  ⟨neighbour i, hn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩

theorem adjacent_point {v : s} (h : j ≠ k) (hi : i ≠ k)
    (hv : (normal i j k h).Disjoint v.val) :
    Nonempty ((plane hs).Neighbour j.castSucc k.castSucc v (adjacent hn i)) := by
  refine ⟨⟨4, by simpa using h, (Fin.castSucc_lt_last j).ne, (Fin.castSucc_lt_last k).ne,
    ⟨normal i j k h, hn (normal_mem i j k h)⟩, ?_, hv, normal_neighbour i j k h hi⟩⟩
  intro l hl
  simp at hl
  exact normal_axis i j k h l hl.1 hl.2

theorem unit_point (hd : directionRows ⊆ s) (h : j ≠ k) (hi : i ≠ k) (he : i ≠ j) :
    ∃ v, Direction (frameData hs) j.castSucc k.castSucc false v ∧
      Nonempty ((plane hs).Neighbour j.castSucc k.castSucc v (adjacent hn i)) := by
  have hj : j.castSucc ≠ k.castSucc := by simpa using h
  refine ⟨_, positive_direction hs hd hj, adjacent_point hs hn h hi ?_⟩
  have hg := fixed_sum hd hj
  apply normal_direction
  · intro l
    rw [(hg l).1]
    simp [direction, rows, constantOffDiagonal, he]
  · intro l
    rw [(hg l).2]
    simp [direction, columns, constantOffDiagonal, he.symm]

theorem quadratic_disjoint {v : MeasurementRow} (h : i ≠ k)
    (hv : Resolution.trivial.Pair v i.castSucc k.castSucc (coefficient 1) 1) :
    (normal i i k h).Disjoint v := by
  have hj : i.castSucc ≠ k.castSucc := by simpa using h
  have hu : Resolution.trivial.Represents (normal i i k h)
      (fun _ => transverse i.castSucc k.castSucc (columns i i))
      (fun _ => transverse i.castSucc k.castSucc (rows i i)) :=
    fun _ _ _ => ⟨1, 1, (one_smul ℂ _).symm, (one_smul ℂ _).symm⟩
  apply hu.disjoint hv
  intro l _
  rw [transverse_left, transverse_right]
  simp [Resolution.vector, basis, coefficient, rows, columns, constantOffDiagonal, hj, hj.symm]

theorem quadratic_point (hd : directionRows ⊆ s)
    (hr : Resolution.trivial.transportRows (coefficient 1) 1 ⊆ s)
    {v : s} (hv : Resolution.trivial.Point v.val (coefficient 1) 0 1) (hi : i ≠ k) :
    ∃ w, AxisChange (frameData hs) 0 2 v i.castSucc k.castSucc w ∧
      Nonempty ((plane hs).Neighbour i.castSucc k.castSucc w (adjacent hn i)) := by
  have ha : Resolution.Nonnegative (coefficient 1) := family.coefficient_eval.nonnegative
  have hj : i.castSucc ≠ k.castSucc := by simpa using hi
  obtain ⟨w, e, hw⟩ := Resolution.transport hs hd (.horizontal ha) hr (by decide) hj hv.horizontal
  exact ⟨w, e, adjacent_point hs hn hi hi (quadratic_disjoint hi hw)⟩

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
