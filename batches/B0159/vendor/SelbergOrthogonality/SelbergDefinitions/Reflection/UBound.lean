module

public import SelbergDefinitions.Reflection.Map

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def a : ℝ := 3 / 8 - A.P.θ / 2

def ρ : ℝ := (2 : ℝ) ^ (-A.a)

def w (p : Nat.Primes) : ℝ := (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))

def v (k : ℕ) : ℝ := ((k : ℝ) + 3) ^ A.P.CL * A.ρ ^ k

def Wsum : ℝ := ∑' p, A.w p

def Vsum : ℝ := ∑' k, A.v k

def CU : ℝ := 4 * (1 + A.P.CL) * A.Wsum * A.Vsum

def lo : ℝ := -1 / 8 - A.P.θ / 2

def Zl : ℝ := ∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + A.a))

end Data
end Selberg.Reflection
