module

public import B0189.Incidence.QuadraticRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix PlaneConfiguration Resolution
open scoped Classical ComplexOrder

theorem ProjectiveRows.biUnion {I : Type} [Fintype I] {k l : ℕ} (f : I → Finset MeasurementRow)
    (hf : ∀ i, ProjectiveRows (f i) k l) :
    ProjectiveRows (Finset.univ.biUnion f) (Fintype.card I * k) (Fintype.card I * l) := by
  constructor
  · simpa only [Finset.card_univ] using
      Bounds.biUnion Finset.univ f (fun i _ => (hf i).toBounds)
  · intro t h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (hf i).projective t hi

namespace SignMeasurements

variable {J : Type} (a : SignMeasurements J)

def signValue : Scalar 2 := (![-1, 1], ![-1, 1])

theorem signValue_squared : signValue * signValue = 1 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [signValue]

theorem signValue_nonnegative : Nonnegative signValue := by
  intro i
  fin_cases i <;> simp [signValue]

def measurement (i : J) := Resolution.dichotomy (a.P i) (a.positive i) (a.square i)

theorem sign_point (i : J) :
    (a.measurement i).Point (a.binarySquare i).value signValue 0 1 := by
  have h := (a.binarySquare i).represents (MagicSquare.columnIndex 1 (false, false))
  intro j k he
  obtain ⟨u, v, hu, hv⟩ := h j k he
  refine ⟨u, v, hu.trans ?_, hv.trans ?_⟩
  · rw [SquareMeasurement.X, squareVector_value]
    exact congrArg (u • ·) (direction_triple signValue.1 j)
  · rw [SquareMeasurement.Y, squareVector_value]
    exact congrArg (v • ·) (direction_triple signValue.2 j)

theorem sign_eval (i : J) : (a.measurement i).Evaluation a.input (signTerm i) signValue :=
  .input _ (a.sign_point i) signValue_nonnegative

theorem involution (i : J) :
    Equation a.input (.mul (signTerm i) (signTerm i)) (.variable .one) 7 7 := by
  have h := a.sign_eval i
  apply (h.mul h (h.nonnegative.mul h.nonnegative)).equation (a.one _) (by decide)
  rw [signValue_squared]
  simp

theorem sign_rows [Fintype J] :
    ∃ r : Finset MeasurementRow,
      ProjectiveRows r (Fintype.card J * 7 + 55) (Fintype.card J * 7) ∧
      ∀ {s : Finset MeasurementRow} (h : a.rows ⊆ s), r ⊆ s → SignEquations (a.system h) := by
  choose f hf he using fun i => a.equation (a.involution i)
  obtain ⟨t, ht, et⟩ := a.equation a.quadratic_rows
  refine ⟨Finset.univ.biUnion f ∪ t, ?_, ?_⟩
  · simpa using (ProjectiveRows.biUnion f hf).union ht
  · intro s h hs
    obtain ⟨hl, hr⟩ := Finset.union_subset_iff.mp hs
    exact ⟨fun i => he i h (fun _ hx => hl
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)), et h hr⟩

end SignMeasurements

end B0189.Incidence.MeasurementRow

end
