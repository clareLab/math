module

public import B0189.Haemers.Measurement
public import B0189.Haemers.ExceptionalRow
public import B0189.Haemers.Capacity

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

attribute [local instance] matrixAlgebra

theorem singleMeasurementBound : SingleMeasurementBound := by
  rintro G m d hd P ⟨hp, hs, ho⟩ (rfl | ⟨x, hx⟩)
  · rw [Nat.cast_zero]
    exact fractionalHaemersBound_nonneg _ _
  obtain ⟨Q, hQ, hmul, hzero⟩ := exists_idempotents_of_sum_one (P x) (hs x)
  let R := fun v => if v = x then Q else P v
  have hR : ∀ v, ∑ y, R v y = 1 := by
    intro v
    unfold R
    split
    · exact hQ
    · exact hs v
  have hm : ∀ v y z, R v y * R v z = if y = z then R v y else 0 := by
    intro v y z
    unfold R
    split
    · exact hmul y z
    · exact projection_measurement_mul (P v) (hs v) (hp v) (hx v ‹v ≠ x›) y z
  have hZ : ∀ v w y z, v ≠ x → v ≠ w → G.rel y z → R v y * R w z = 0 := by
    intro v w y z hv hvw hyz
    have h := ho v w y z hvw hyz
    simp only [R, hv, ↓reduceIte]
    split
    · subst w
      exact hzero z _ h
    · exact h
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := ℂ)
  refine fractionalHaemersBound_of_exceptional_row (matrixTracialState scalarState d hd)
    (fun v y => φ (R v y)) x (fun v => ?_) (fun v y z => ?_) (fun v w y z hv hvw hyz => ?_)
  · rw [← map_sum, hR v, map_one]
  · rw [← map_mul, hm v y z]
    split <;> simp
  · rw [← map_mul, hZ v w y z hv hvw hyz, map_zero]

end B0189

end
