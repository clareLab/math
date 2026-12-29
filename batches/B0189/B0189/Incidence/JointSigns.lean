module

public import B0189.Incidence.JointEvaluation

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

open Matrix PlaneConfiguration Resolution
open scoped Classical ComplexOrder

variable {J : Type} (a : SignMeasurements J) {n : ℕ} (p : Resolution n)

def sign (i : J) : Effect := 1 - 2 * a.P i

theorem joint_one : p.JointEvaluation a.input (.variable .one) 1 := by
  refine ⟨fun _ => 1, ?_, by simp⟩
  simpa [realPair, show (1 : Scalar n) = (fun _ => 1, fun _ => 1) from rfl] using a.one p

theorem joint_zero : p.JointEvaluation a.input (.variable .zero) 0 :=
  ⟨fun _ => 0, by
    rw [show realPair (fun _ : Fin n => 0) = 0 by
      apply Prod.ext <;> funext i <;> simp [realPair]]
    exact a.zero p, by simp⟩

theorem joint_negative : p.JointEvaluation a.input (.variable .negOne) (-1) := by
  refine ⟨fun _ => -1, ?_, by simp⟩
  have he : realPair (fun _ : Fin n => -1) = -1 := by
    apply Prod.ext <;> funext i <;> simp [realPair]
  rw [he]
  exact a.negative p

variable {p}

def eigenvalue (p : Resolution n) (i : J) (k : Fin n) : ℝ :=
  if p.effect k * a.P i = p.effect k then -1 else 1

theorem joint_point {i : J} (h : p.Diagonalizes (a.P i)) :
    p.Point (a.binarySquare i).value (realPair (a.eigenvalue p i)) 0 1 := by
  intro k j he
  by_cases hk : p.effect k * a.P i = p.effect k
  · have hh : (a.measurement i).effect 0 * (a.binarySquare i).value.effect j ≠ 0 := by
      change a.P i * _ ≠ 0
      intro hz
      exact he (by rw [← hk, mul_assoc, hz, mul_zero])
    have e : (a.eigenvalue p i k : ℂ) = -1 := by simp [eigenvalue, hk]
    obtain ⟨x, y, hx, hy⟩ := a.sign_point i 0 j hh
    refine ⟨x, y, hx.trans ?_, hy.trans ?_⟩ <;>
      simp [Resolution.triple, realPair, e, signValue]
  · have hz := (h k).resolve_left hk
    have hh : (a.measurement i).effect 1 * (a.binarySquare i).value.effect j ≠ 0 := by
      change (1 - a.P i) * _ ≠ 0
      intro hu
      have hb : p.effect k * (1 - a.P i) = p.effect k := by rw [mul_sub, mul_one, hz, sub_zero]
      exact he (by rw [← hb, mul_assoc, hu, mul_zero])
    have e : (a.eigenvalue p i k : ℂ) = 1 := by simp [eigenvalue, hk]
    obtain ⟨x, y, hx, hy⟩ := a.sign_point i 1 j hh
    refine ⟨x, y, hx.trans ?_, hy.trans ?_⟩ <;>
      simp [Resolution.triple, realPair, e, signValue]

theorem joint_sign {i : J} (h : p.Diagonalizes (a.P i)) :
    p.JointEvaluation a.input (signTerm i) (a.sign i) := by
  refine ⟨a.eigenvalue p i, .input _ (a.joint_point h) (realPair_nonnegative _), ?_⟩
  intro k
  rw [sign, two_mul, mul_sub, mul_one, mul_add, eigenvalue]
  split
  · rw [‹p.effect k * a.P i = p.effect k›, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul]
    abel
  · rw [(h k).resolve_left ‹_›]
    simp

theorem joint_twice {i : J} (h : p.Diagonalizes (a.P i)) :
    p.JointEvaluation a.input (twiceTerm i) (2 * a.P i) := by
  have e : 1 + -1 * a.sign i = 2 * a.P i := by
    rw [neg_one_mul, sign, ← sub_eq_add_neg, sub_sub_cancel]
  exact e ▸ (a.joint_one p).add ((a.joint_negative p).mul (a.joint_sign h))

end B0189.Incidence.MeasurementRow.SignMeasurements

end
