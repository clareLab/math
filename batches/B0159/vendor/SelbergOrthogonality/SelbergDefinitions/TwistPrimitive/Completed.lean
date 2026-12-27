module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section
open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

def xiR (A : Archimedean) (m : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ := s ^ m * A.factor s * g s

def xi (A : Archimedean) (m : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  if 0 < s.re then xiR A m g s else A.root * conj (xiR A m g (1 - conj s))

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
end Selberg.Explicit
