module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Norm.Basic

@[expose] public section

noncomputable section
open NumberField

namespace Selberg.Artin

abbrev Eis : Type := CyclotomicField 3 ℚ

instance : IsCyclotomicExtension {3} ℚ Eis := CyclotomicField.isCyclotomicExtension 3 ℚ

abbrev O : Type := 𝓞 Eis

def η : O := (IsCyclotomicExtension.zeta_spec 3 ℚ Eis).toInteger

def cx (a : O) : ℤ := Classical.epsilon fun x : ℤ => ∃ y : ℤ, a = x + y * η

def cy (a : O) : ℤ := Classical.epsilon fun y : ℤ => a = cx a + y * η

def nf (a : O) : ℤ := cx a ^ 2 - cx a * cy a + cy a ^ 2

end Selberg.Artin
