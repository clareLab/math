module

public import B0189.Incidence.EquationRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

open Matrix PlaneConfiguration
open scoped ComplexOrder

structure Context (P Q R T : Effect) : Prop where
  first : P * Q = Q * P
  second : P * R = R * P
  third : Q * R = R * Q
  product : (1 - 2 * P) * (1 - 2 * Q) * (1 - 2 * R) = 1 - 2 * T

variable {J : Type} [Fintype J] (a : SignMeasurements J) {i j k l : J}

theorem context_rows (e : Context (a.P i) (a.P j) (a.P k) 0) :
    a.Realization 13 91 (fun h => (a.system h).Equation (triple i j k) (.variable .one)) := by
  obtain ⟨p, hi, hj, hk⟩ := a.three e.first e.second e.third
  have he : a.sign i * a.sign j * a.sign k = 1 := by simpa [sign] using e.product
  apply a.equation
  exact (((a.joint_sign hi).mul (a.joint_sign hj)).mul (a.joint_sign hk)).equation
    (a.joint_one p) (by decide) he

theorem last_column_rows (e : Context (a.P i) (a.P j) (a.P k) (a.P l))
    (hil : a.P i * a.P l = a.P l * a.P i) (hjl : a.P j * a.P l = a.P l * a.P j)
    (hkl : a.P k * a.P l = a.P l * a.P k) :
    a.Realization 13 195 (fun h => (a.system h).Equation (triple i j k) (signTerm l)) := by
  obtain ⟨p, hi, hj, hk, hl⟩ := a.four e.first e.second e.third hil hjl hkl
  apply a.equation
  exact (((a.joint_sign hi).mul (a.joint_sign hj)).mul (a.joint_sign hk)).equation
    (a.joint_sign hl) (by decide) e.product

theorem support_rows (hij : a.P i * a.P j = a.P j * a.P i)
    (h : a.P i * a.P j = a.P j) :
    a.Realization 21 63 (fun hs => (a.system hs).Equation
      (.mul (.add (.variable .one) (signTerm i)) (signTerm j))
      (.add (.variable .one) (signTerm i))) := by
  obtain ⟨p, hi, hj⟩ := a.pair hij
  have g := (a.joint_one p).add (a.joint_sign hi)
  apply a.equation
  apply (g.mul (a.joint_sign hj)).equation g (by decide)
  simp only [sign, two_mul, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, h]
  abel

theorem sum_rows (hij : a.P i * a.P j = a.P j * a.P i)
    (hik : a.P i * a.P k = a.P k * a.P i) (hjk : a.P j * a.P k = a.P k * a.P j)
    (h : a.P i + a.P j + a.P k = 1) :
    a.Realization 61 427 (fun hs => SumEquation (a.system hs) i j k) := by
  obtain ⟨p, hi, hj, hk⟩ := a.three hij hik hjk
  have g := a.joint_one p
  have e := (((a.joint_twice hi).add (a.joint_twice hj)).add (a.joint_twice hk)).equation
    (g.add g) (by decide) (by rw [← mul_add, ← mul_add, h, two_mul])
  apply a.equation
  simpa [Resolution.length, twiceTerm, signTerm, variableTerm] using e

end B0189.Incidence.MeasurementRow.SignMeasurements

end
