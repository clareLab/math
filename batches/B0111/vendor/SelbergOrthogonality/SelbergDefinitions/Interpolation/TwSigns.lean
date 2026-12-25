module

public import SelbergDefinitions.Interpolation.KernelFull

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg
namespace Interpolation

def blockB (M : ℕ) : ℝ := (M : ℝ) ^ (1 / 50 : ℝ)

end Interpolation
end Selberg
