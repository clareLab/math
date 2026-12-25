module

public import SelbergDefinitions.Induction.Real

@[expose] public section

noncomputable section
open MeasureTheory Measure Topology ENNReal Matrix Set Finset
open Selberg.Automorphic.Measure

namespace Selberg.Induction.ArchModel
variable {n : ℕ}

def modCharR (n : ℕ) (b : GL (Fin n) ℝ) : ℝ :=
  ∏ i : Fin n, ((b : Mat n) i i) ^ ((n : ℝ) - 1 - 2 * i.val)

end Selberg.Induction.ArchModel
