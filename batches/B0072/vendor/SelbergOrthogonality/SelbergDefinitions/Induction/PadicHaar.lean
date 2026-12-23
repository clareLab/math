module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import SelbergDefinitions.Automorphic.Arch.Lie
public import SelbergDefinitions.Automorphic.Defs
public import SelbergDefinitions.Induction.Averages

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel
variable {p n : ℕ} [Fact p.Prime]

instance compactK : CompactSpace (K p n) := by
  apply isCompact_iff_compactSpace.mp
  let S : Set (Mat p n) := {M | Near 0 M}
  have hs : IsCompact S := by
    have hr : IsCompact (Set.univ.pi fun i => Set.univ.pi fun j =>
        Metric.closedBall ((1 : Mat p n) i j) ((p : ℝ) ^ (-((0 : ℕ) : ℤ)))) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    simpa [S, Near, Set.pi, Metric.mem_closedBall, dist_eq_norm] using! hr
  have ht := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hs.prod (hs.image MulOpposite.continuous_op))
  convert ht using 1
  ext g
  change _ ↔ g.val ∈ S ∧ MulOpposite.op (g⁻¹).val ∈ MulOpposite.op '' S
  refine and_congr Iff.rfl ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨x,hx,he⟩
  exact MulOpposite.op_injective he ▸ hx

end Selberg.Induction.PadicModel
