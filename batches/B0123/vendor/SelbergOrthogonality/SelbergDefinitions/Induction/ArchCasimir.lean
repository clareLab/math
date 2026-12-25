module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import SelbergDefinitions.Automorphic.Arch.CasK
public import SelbergDefinitions.Automorphic.Measure.Iwasawa

@[expose] public section

noncomputable section
open Finset Matrix PowerSeries
open Selberg Selberg.Automorphic.Arch Selberg.Automorphic.Measure

namespace Selberg.Induction.ArchModel
section Scalar

def hcShift (n : ℕ) (w : ℂ) : ℂ := w + ((n : ℂ) - 1) / 2

def hcDenom (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  (μ.map fun w => 1 - PowerSeries.C (hcShift n w) * PowerSeries.X).prod

def hcNumer (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  (μ.map fun w => 1 - PowerSeries.C (hcShift n w + 1) * PowerSeries.X).prod

def hcSeries (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  1 - hcNumer n μ * (hcDenom n μ)⁻¹

def hcScalar (n k : ℕ) (μ : Multiset ℂ) : ℂ :=
  PowerSeries.coeff (k + 1) (hcSeries n μ)

end Scalar
end Selberg.Induction.ArchModel
