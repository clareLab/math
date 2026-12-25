module

public import Mathlib.MeasureTheory.Function.Floor
public import SelbergDefinitions.Interpolation.ManyError
public import SelbergDefinitions.Interpolation.Space

@[expose] public section

noncomputable section
open Finset Real Set MeasureTheory
open scoped ComplexConjugate Classical

namespace Selberg.Interpolation
namespace Data
variable (D : Data)

def Summ (f : ℝ → ℂ) : Prop :=
  Summable (fun j : ℕ => D.block 1 (2 ^ j) f 1) ∧
    ∀ I : Idx, D.Retained I → ∀ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      Summable (fun j : ℕ => D.localErr (D.block (D.X I) (2 ^ j) f) I x)

end Data
end Selberg.Interpolation
