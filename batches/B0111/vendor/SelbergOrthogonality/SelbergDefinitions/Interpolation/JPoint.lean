module

public import SelbergDefinitions.Interpolation.ELin
public import SelbergDefinitions.Interpolation.JAbel

@[expose] public section

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace Selberg.Interpolation
namespace Data
variable (D : Data)

def Jp (I : Idx) (z : Fin 2 → ℂ) (x : ℝ) : ℂ :=
  if x < D.L then 0 else
    ∑' m : ℕ, D.b m * (mainLevels.piece (D.bigP I.1) I.2.1 I.2.2).indicator
      (fun y => recover 2 (D.X I) (D.H I) z y) (m * x)

end Data
end Selberg.Interpolation
