module

public import SelbergDefinitions.Reflection.Main

@[expose] public section

noncomputable section
open Complex
open scoped ComplexConjugate

namespace Selberg.Reflection.Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def withU (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) : Data ι :=
  { A with u := u, u_le := hu }

variable {A}
end Selberg.Reflection.Data
