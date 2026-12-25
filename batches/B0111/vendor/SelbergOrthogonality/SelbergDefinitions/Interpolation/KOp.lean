module

public import SelbergDefinitions.Interpolation.UOp

@[expose] public section

noncomputable section
open Finset Real Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Selberg.Interpolation
namespace Data
variable (D : Data)

def Jsp (σ₂ : ℝ) (I : Idx) (z : Fin 2 → ℂ) : Sp constructionVarpi σ₂ :=
  if h : MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂) then h.toLp _ else 0

end Data
end Selberg.Interpolation
