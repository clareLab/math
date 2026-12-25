module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Order.IntermediateValue
public import SelbergDefinitions.Interpolation.JPoint
public import SelbergDefinitions.Statement.ShortPrimes

@[expose] public section

noncomputable section
open Finset Real Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Selberg.Interpolation

structure UGood (D : Data) (δ : ℝ) : Prop where
  hd : 3 ≤ D.d
  hL : 1 ≤ D.L
  hδ : 0 ≤ δ
  summ : ∀ g : ℝ → ℂ, IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0) →
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) → D.Summ g
  ser : ∀ g : ℝ → ℂ, IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0) →
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
    ∫⁻ x in Ici (D.L : ℝ), ∑' m : ℕ, ‖D.b m * D.E g (m * x)‖ₑ ≤
      ENNReal.ofReal (δ * testNorm constructionVarpi g)
  low : ∀ g : ℝ → ℂ, IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0) →
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 4 →
    ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.U g x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (δ * testNorm constructionVarpi g)

namespace Data
variable (D : Data)

def Ufun (σ₂ : ℝ) (g : Sp constructionVarpi σ₂) : Sp constructionVarpi σ₂ :=
  if h : MemLp (D.U g) 1 (spM constructionVarpi σ₂) then h.toLp _ else 0

end Data
end Selberg.Interpolation
