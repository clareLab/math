module

public import SelbergDefinitions.Reflection.SolLambda

@[expose] public section

noncomputable section
open Complex Filter Topology
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace GammaData
variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

def lgG (i : ι) (t : ℝ) : ℂ :=
  deriv (Γ.G i) (1 / 2 + pt 0 t) * I / Γ.G i (1 / 2 + pt 0 t)

def thG (i : ι) (t : ℝ) : ℝ :=
  (Γ.G i (1 / 2 + pt 0 0)).arg + (∫ s in (0 : ℝ)..t, Γ.lgG i s).im

def c0 (i : ι) : ℝ := (-Γ.ω i).arg / 2

end GammaData
namespace Sol
variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

def phase (i : ι) (t : ℝ) : ℝ := Γ.thG i t + (F.D i (pt 0 t)).im

def zeroOrd (i : ι) (n : ℤ) : ℝ :=
  Classical.epsilon (fun t => F.phase i t = Γ.c0 i + n * Real.pi)

end Sol
end Selberg.Reflection
