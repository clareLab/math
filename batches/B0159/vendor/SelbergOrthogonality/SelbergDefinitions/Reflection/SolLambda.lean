module

public import SelbergDefinitions.Reflection.Sol

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace Sol
variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

def Xi (i : ι) (z : ℂ) : ℂ :=
  (Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z)) * cexp (Γ.Cc F.D P.θ i z)

def E1 (i : ι) (z : ℂ) : ℂ := Γ.B F.D i z * cexp (Γ.Cc F.D (P.θ / 4) i z)

open Classical in
def Lz (i : ι) (z : ℂ) : ℂ :=
  if P.θ / 2 ≤ z.re then F.E1 i z
  else if z.re ≤ -(P.θ / 2) then Γ.ω i * F.E1 (X.bar i) (-z)
  else F.Xi i z

def Lam (i : ι) (s : ℂ) : ℂ := F.Lz i (s - 1 / 2)

end Sol
end Selberg.Reflection
