module

public import SelbergOrthogonality.GapTwo.Voronoi

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set

namespace Selberg.GapTwo

def termN (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (c σ : ℝ) (n : ℕ) (X : ℝ) : ℂ :=
  ∑ ℓ : Fin 2, (cp ℓ * Tm A f X c σ (-1) ℓ n + cm ℓ * Tm A f X c σ 1 ℓ n) + Rm A cp cm f X c σ n

def XMn (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (c σ : ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * termN A cp cm f c σ n X

end Selberg.GapTwo
