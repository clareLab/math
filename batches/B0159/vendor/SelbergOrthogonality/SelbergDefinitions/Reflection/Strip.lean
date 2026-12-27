module

public import SelbergDefinitions.Reflection.Sol
public import SelbergDefinitions.Reflection.TBound

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι]

structure Fix (A : Data ι) where
  Dp : ι → ℝ → ℂ
  Dm : ι → ℝ → ℂ
  ball : A.Γ.Ball Dp Dm
  eq_p : ∀ i t, A.T Dp Dm i (pt A.P.θ t) = Dp i t
  eq_m : ∀ i t, A.T Dp Dm i (pt (-A.P.θ) t) = Dm i t

namespace Fix
variable {A : Data ι} (F : A.Fix) (hS : A.Small)

def D : ι → ℂ → ℂ := A.T F.Dp F.Dm

end Fix
end Data
end Selberg.Reflection
