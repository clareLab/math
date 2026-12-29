module

public import B0189.Incidence.ExpressionRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix PlaneConfiguration Resolution
open scoped ComplexOrder

namespace Resolution

variable {n : ℕ} (p : Resolution n)

theorem direction_triple (z : Fin n → ℂ) (i : Fin n) :
    direction 0 2 (z i) = triple z 0 1 i := by
  funext k
  fin_cases k <;> simp [direction, basis, triple]

theorem scalar_point (x y : ℂ) (h : x * y = 1) :
    p.Point (SquareMeasurement.scalar 0 x y h).value (fun _ => x, fun _ => y) 0 1 := by
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul]
  · exact (SquareMeasurement.scalar_X 0 (by decide) x y h j).trans
      (direction_triple (fun _ => x) i)
  · exact (SquareMeasurement.scalar_Y 0 (by decide) x y h j).trans
      (direction_triple (fun _ => y) i)

theorem Nonnegative.mul {a b : Scalar n} (ha : Nonnegative a) (hb : Nonnegative b) :
    Nonnegative (a * b) := by
  intro i
  change a.1 i * b.1 i * (a.2 i * b.2 i) ≥ 0
  rw [mul_mul_mul_comm]
  exact mul_nonneg (ha i) (hb i)

end Resolution

namespace SignMeasurements

variable {J : Type} (a : SignMeasurements J)

def input : Input (Option J) → MeasurementRow
  | .zero => axis 2
  | .one => (SquareMeasurement.unit 0).value
  | .negOne => negativePoint
  | .variable none => SquareMeasurement.quadratic.value
  | .variable (some i) => (a.binarySquare i).value

variable {n : ℕ} (p : Resolution n)

theorem zero : p.Evaluation a.input (.variable .zero) 0 := by
  refine .input _ ?_ zero_nonnegative
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;> change basis 2 = _ <;>
    funext l <;> fin_cases l <;> simp [basis, Resolution.triple]

theorem one : p.Evaluation a.input (.variable .one) 1 :=
  .input _ (p.scalar_point 1 1 (one_mul _)) one_nonnegative

theorem negative : p.Evaluation a.input (.variable .negOne) (-1) := by
  refine .input _ ?_ one_nonnegative.neg
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;> rfl

def root (n : ℕ) : Scalar n := (fun _ => 6 - quadraticUnit, fun _ => quadraticUnit)

theorem root_nonnegative : Nonnegative (root n) := by
  intro i
  change 0 ≤ (6 - quadraticUnit) * quadraticUnit
  rw [show (6 - quadraticUnit) * quadraticUnit = 1 by linear_combination -quadraticUnit_eq]
  exact zero_le_one

theorem quadratic : p.Evaluation a.input (variableTerm none) (root n) :=
  .input _ (p.scalar_point (6 - quadraticUnit) quadraticUnit
    (by linear_combination -quadraticUnit_eq)) root_nonnegative

theorem input_eq [Fintype J] {s : Finset MeasurementRow} (h : a.rows ⊆ s)
    (j : Input (Option J)) : ((a.system h).input j).val = a.input j := by
  rcases j with _ | _ | _ | (_ | i) <;> rfl

theorem equation [Fintype J] {u w : Term (Option J)} {k l : ℕ}
    (e : Resolution.Equation a.input u w k l) :
    ∃ r : Finset MeasurementRow, ProjectiveRows r k l ∧
      ∀ {s : Finset MeasurementRow} (h : a.rows ⊆ s), r ⊆ s → (a.system h).Equation u w := by
  obtain ⟨r, hr, he⟩ := e
  exact ⟨r, hr, fun h => he (a.frameData_subset.trans h) _ (a.input_eq h)⟩

end SignMeasurements

end B0189.Incidence.MeasurementRow

end
