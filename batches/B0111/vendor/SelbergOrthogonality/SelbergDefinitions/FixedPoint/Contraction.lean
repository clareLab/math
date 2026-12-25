module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import SelbergDefinitions.FixedPoint.Local

@[expose] public section

noncomputable section
open Filter Set Finset Real
open scoped Topology

namespace Selberg.FixedPoint

def cOf {ι : Type*} (idx : ℕ → ι) (v : ℕ → ℝ) (u : ι → Fin 2 → ℂ) (p : ℕ) : ℂ :=
  u (idx p) 0 + u (idx p) 1 * (v p : ℂ)

def rcoef (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then 0 else eulerCoeff (corrFactor S L ε c) n

end Selberg.FixedPoint
