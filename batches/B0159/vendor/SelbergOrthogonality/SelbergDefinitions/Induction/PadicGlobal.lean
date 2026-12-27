module

public import SelbergDefinitions.Induction.PadicHaar

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Classical
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel
section GlobalSetup
variable {n : ℕ}

abbrev FinFun (n : ℕ) := FinG n → ℂ

def PiFin (α : ℕ → Fin n → ℂ) : Submodule ℂ (FinFun n) :=
  Submodule.span ℂ (Set.range fun h : FinG n => fun g : FinG n => spherical α (g * h))

end GlobalSetup
end Selberg.Induction.PadicModel
