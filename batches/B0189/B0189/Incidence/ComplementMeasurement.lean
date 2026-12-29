module

public import B0189.Incidence.NeighbourMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix

def complement (i : Fin 4) (j k : Fin 5) : MeasurementRow :=
  binary (rayProjection i) (rayProjection_positive i) (rayProjection_square i)
    (basis j) (basis j) (basis k) (basis k)
    (by rw [basis_left]; simp [basis]) (by rw [basis_left]; simp [basis])

theorem complement_projective (i : Fin 4) (j k : Fin 5) : (complement i j k).Projective :=
  binary_projective _ _ _ _ _ _ _ _ _

theorem complement_neighbour (i j : Fin 4) :
    (complement i j.castSucc 4).Disjoint (neighbour i) := by
  intro u v h
  change Fin 2 at u v
  fin_cases u <;> fin_cases v
  · exact ⟨axis_off _ _ (Fin.castSucc_lt_last j).ne, axis_off _ _ (Fin.castSucc_lt_last j).ne'⟩
  · exfalso
    apply h
    change rayProjection i * (1 - rayProjection i) = 0
    rw [mul_sub, Matrix.mul_one, rayProjection_square, sub_self]
  · exfalso
    apply h
    change (1 - rayProjection i) * rayProjection i = 0
    rw [sub_mul, Matrix.one_mul, rayProjection_square, sub_self]
  · change basis 4 ⬝ᵥ fromColumn columns i = 0 ∧ fromRow rows i ⬝ᵥ basis 4 = 0
    rw [basis_left, basis_right]
    change fromColumn columns i (Fin.last 4) = 0 ∧ fromRow rows i (Fin.last 4) = 0
    simp only [fromColumn, fromRow, extendZero, Fin.snoc_last, and_self]

theorem normal_axis (i j k : Fin 4) (h : j ≠ k) (l : Fin 5)
    (hj : l ≠ j.castSucc) (hk : l ≠ k.castSucc) : (axis l).Disjoint (normal i j k h) := by
  apply disjoint_axis
  intro u
  change transverse j.castSucc k.castSucc _ l = 0 ∧ transverse j.castSucc k.castSucc _ l = 0
  simp [transverse, basis, hj.symm, hk.symm]

end B0189.Incidence.MeasurementRow

end
