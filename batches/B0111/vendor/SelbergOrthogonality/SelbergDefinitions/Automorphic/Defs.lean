module

public import Mathlib

@[expose] public section

noncomputable section
open Filter
open scoped ComplexConjugate

namespace Selberg.Automorphic

abbrev ParameterSystem := ℕ → Multiset ℂ

def rankinFactor (S T : ParameterSystem) (p : ℕ) (s : ℂ) : ℂ :=
  ((S p).map fun α => ((T p).map fun β => (1 - α * conj β * (p : ℂ) ^ (-s))⁻¹).prod).prod

end Selberg.Automorphic
