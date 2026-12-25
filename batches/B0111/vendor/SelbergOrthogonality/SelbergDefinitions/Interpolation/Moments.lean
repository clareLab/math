module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

noncomputable section
open Finset Real Matrix

namespace Selberg.Interpolation

def primesIn (X H : ℝ) : Finset ℕ := (Finset.Ico ⌈X⌉₊ ⌈X + H⌉₊).filter Nat.Prime

def coord (X H x : ℝ) : ℝ := (x - X) / H

def gram (J : ℕ) (X H : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun r r' => Real.log X / H * ∑ p ∈ primesIn X H, coord X H p ^ (r.val + r'.val)

def moment (J : ℕ) (X H : ℝ) (g : ℕ → ℂ) (r : Fin J) : ℂ :=
  ∑ p ∈ primesIn X H, (coord X H p : ℂ) ^ r.val * g p

def recover (J : ℕ) (X H : ℝ) (z : Fin J → ℂ) (x : ℝ) : ℂ :=
  (Real.log X / H : ℝ) * ∑ r : Fin J, (coord X H x : ℂ) ^ r.val *
    (((gram J X H)⁻¹).map Complex.ofReal *ᵥ z) r

end Selberg.Interpolation
