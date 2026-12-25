module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import SelbergDefinitions.FixedPoint.Short
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.FixedPoint

def corrFactor (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) (p : ℕ) : PowerSeries ℂ :=
  if p < L then 1 else signed (ε p) (S.A0 p) * (S.Q (ε p) p (c p))⁻¹

def initFactor (S : LocalData) (ε : ℕ → ℤˣ) (p : ℕ) : PowerSeries ℂ := (signed (ε p) (S.A0 p))⁻¹

variable {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ}
end Selberg.FixedPoint
