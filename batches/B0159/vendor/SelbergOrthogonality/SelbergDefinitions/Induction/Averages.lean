module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import SelbergDefinitions.Induction.LocalBase

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel
variable {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
section
variable [MeasurableSpace H] [BorelSpace H]

def prob (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] : Measure H := haarMeasure ⊤

end

def avg (F : H → ℂ) : ℂ := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  exact ∫ h, F h ∂prob H

end Selberg.Induction.PadicModel
