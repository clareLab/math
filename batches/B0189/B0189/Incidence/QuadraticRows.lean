module

public import B0189.Incidence.InputRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

open Matrix PlaneConfiguration Resolution
open scoped ComplexOrder

variable {J : Type} {a : SignMeasurements J} {n : ℕ} {p : Resolution n}

theorem constant {u : Term (Option J)} {x : Scalar n}
    (h : p.Evaluation a.input u x) (m : ℕ) :
    p.Evaluation a.input (constantTerm m u) ((m : Scalar n) * x) := by
  induction m with
  | zero => simpa [constantTerm] using a.zero p
  | succ m ih =>
    cases m with
    | zero => simpa [constantTerm] using h
    | succ m =>
      have hn : Nonnegative ((↑(m + 1 + 1) : Scalar n) * x) := by
        apply Nonnegative.mul _ h.nonnegative
        intro i
        simp only [Prod.fst_natCast, Prod.snd_natCast, Pi.natCast_apply]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [Nat.cast_succ (m + 1), add_mul, one_mul, add_comm _ x] at hn ⊢
      exact .add h ih hn

theorem root_equation :
    root n * root n + 1 = ((↑(6 : ℕ) : Scalar n) * 1) * root n := by
  ext i
  · simp [root]
    linear_combination quadraticUnit_eq
  · simp [root]
    exact quadraticUnit_eq

theorem coefficient_nonnegative :
    Nonnegative ((((↑(2 : ℕ) : Scalar n) * 1) * root n) + ((↑(13 : ℕ) : Scalar n) * -1)) := by
  intro i
  have he : (2 * (6 - quadraticUnit) + -(13 : ℂ)) * (2 * quadraticUnit + -(13 : ℂ)) = 17 := by
    linear_combination -4 * quadraticUnit_eq
  simpa [root] using (show 0 ≤ (2 * (6 - quadraticUnit) + -(13 : ℂ)) *
    (2 * quadraticUnit + -(13 : ℂ)) by rw [he]; norm_num)

variable (a)

theorem quadratic_rows :
    Equation a.input (.add (.mul (variableTerm none) (variableTerm none)) (.variable .one))
      (.mul (constantTerm 6 (.variable .one)) (variableTerm none)) 55 0 := by
  have h := a.quadratic Resolution.trivial
  have o := a.one Resolution.trivial
  have r := (constant o 6).mul h ((constant o 6).nonnegative.mul h.nonnegative)
  have hl := (h.mul h (h.nonnegative.mul h.nonnegative)).add o
    (by rw [root_equation]; exact r.nonnegative)
  apply hl.equation r one_pos
  rw [root_equation]
  simp

def coefficient (n : ℕ) : Scalar n :=
  (fun _ => 2 * (6 - quadraticUnit) - 13, fun _ => 2 * quadraticUnit - 13)

theorem coefficient_eval :
    Resolution.trivial.Evaluation a.input (quadraticCoefficient J) (coefficient 1) := by
  have h := a.quadratic Resolution.trivial
  have c := constant (a.one Resolution.trivial) 2
  have r := constant (a.negative Resolution.trivial) 13
  have he := (c.mul h (c.nonnegative.mul h.nonnegative)).add r coefficient_nonnegative
  have e : coefficient 1 =
      ((↑(2 : ℕ) : Scalar 1) * 1) * root 1 + ((↑(13 : ℕ) : Scalar 1) * -1) := by
    ext i <;> simp [root, coefficient, sub_eq_add_neg]
  rw [e]
  exact he

theorem coefficient_rows [Fintype J] :
    ∃ r : Finset MeasurementRow, ProjectiveRows r 104 0 ∧
      ∀ {s : Finset MeasurementRow} (h : a.rows ⊆ s), r ⊆ s →
      ∃ M : s, (plane (a.frameData_subset.trans h)).Represents (a.system h).input
        (quadraticCoefficient J) M ∧ Resolution.trivial.Point M.val (coefficient 1) 0 1 := by
  obtain ⟨r, hr, he⟩ := a.coefficient_eval.realize one_pos
  exact ⟨r, hr, fun h => he (a.frameData_subset.trans h) _ (a.input_eq h)⟩

end B0189.Incidence.MeasurementRow.SignMeasurements

end
