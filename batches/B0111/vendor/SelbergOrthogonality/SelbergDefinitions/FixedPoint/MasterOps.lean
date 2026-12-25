module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import SelbergDefinitions.FixedPoint.Contraction
public import SelbergDefinitions.FixedPoint.PieceIndex
public import SelbergDefinitions.Interpolation.ELin
public import SelbergDefinitions.Recovery.Functional

@[expose] public section

noncomputable section
open Finset Real MeasureTheory Set Filter
open scoped Classical Topology
open Selberg.Interpolation

namespace Selberg.FixedPoint

def FinNorm (σ : ℝ) (g : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun t => ‖g t‖ * t ^ (-σ)) (Ioi 0)

structure ELin (D : Data) : Prop where
  add : ∀ g h, FinNorm constructionVarpi g → FinNorm constructionVarpi h → ∀ x,
    D.E (g + h) x = D.E g x + D.E h x
  smul : ∀ (c : ℝ) g, FinNorm constructionVarpi g → ∀ x, D.E (c • g) x = c • D.E g x

structure EBound (D : Data) (CE : ℝ) : Prop where
  one : ∀ g, FinNorm constructionVarpi g → ‖D.E g 1‖ ≤ CE * testNorm constructionVarpi g
  piece : ∀ g, FinNorm constructionVarpi g → ∀ I, D.Retained I →
    ∀ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      ‖D.E g x‖ ≤ CE * D.X I ^ (-lam I.2.1 - 4 / 1000) * testNorm constructionVarpi g

structure KHyp (D : Data) (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (CK : ℝ) : Prop where
  ret : ∀ I, ¬ D.Retained I → k I = 0
  finv : ∀ I z, FinNorm constructionVarpi (k I z)
  fint : ∀ I z, FinNorm (tau D.d) (k I z)
  kev : ∀ I, D.Retained I → ∀ z, testNorm constructionVarpi (k I z) ≤
    CK * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖
  ket : ∀ I, D.Retained I → ∀ z, testNorm (tau D.d) (k I z) ≤
    CK * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) * ‖z‖

end Selberg.FixedPoint
