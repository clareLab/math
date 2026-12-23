module

public import SelbergDefinitions.Reflection.UBound

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def rc : ℝ := (1 / 4 - A.P.θ) / 4

def c1 : ℝ := A.CU + A.κ * A.Zl

def cη : ℝ := 2 * A.CH / Real.pi * A.Γ.η

structure Small : Prop where
  ℓ_big : ∀ i t, 2 * A.c1 / (A.P.r * A.rc) ≤ A.Γ.ℓ i t
  ℓ_big' : ∀ i t, 8 * Real.log 2 / A.P.θ ≤ A.Γ.ℓ i t
  η_small1 : A.cη ≤ A.P.r * A.rc / 6
  η_small2 : 4 / Real.pi * A.Γ.η * (A.CU + 2 * A.CH) ≤ 1 / 2
  η_small3 : A.Γ.η ≤ Real.pi * A.P.ts / 16
  κ_small1 : A.κ ≤ A.P.ts
  κ_small2 : A.κ ≤ 1 / 4

end Data
end Selberg.Reflection
