module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section
open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure
variable {n : ℕ}

abbrev E (n : ℕ) := Fin n → Fin n → ℝ

instance borelSpace_GL : BorelSpace (GL (Fin n) ℝ) := by
  have isOpenEmbedding_val_GL (n : ℕ) :
      IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    exact Units.isOpenEmbedding_val
  refine ⟨?_⟩
  rw [(isOpenEmbedding_val_GL n).isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
  rfl

def ev (g : GL (Fin n) ℝ) : E n := (g : Matrix (Fin n) (Fin n) ℝ)

end Selberg.Automorphic.Measure
