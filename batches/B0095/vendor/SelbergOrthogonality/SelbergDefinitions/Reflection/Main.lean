module

public import SelbergDefinitions.Reflection.Identity
public import SelbergDefinitions.Reflection.SolLambda

@[expose] public section

noncomputable section
open Complex
open scoped ComplexConjugate

namespace Selberg.Reflection

def Lfac {P : Params} (S : Local P) (p : Nat.Primes) (t : ℝ) (x : ℂ) : ℂ :=
  cexp (∑' k : ℕ, (S.s p (k + 1) t : ℂ) * x ^ (k + 1) / ((k : ℂ) + 1))

end Selberg.Reflection
