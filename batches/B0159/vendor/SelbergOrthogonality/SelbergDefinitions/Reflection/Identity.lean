module

public import SelbergDefinitions.Reflection.Strip

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def logLocal (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  (A.S.s p (k + 1) (T p) : ℂ) * A.X.val i p ^ (k + 1) * (p : ℂ) ^ (-(((k : ℂ) + 1) * s)) /
    ((k : ℂ) + 1)

def LogF (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) : ℂ := ∑' p, ∑' k, A.logLocal T i s p k

end Data
end Selberg.Reflection
