module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SelbergDefinitions.Recovery.Basic

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff

namespace Selberg

def dyadT : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 ^ k

def omegaBump (t : ℝ) : ℝ := Real.smoothTransition ((4 - t ^ 2) / 3)

def omegaCut : ℕ → ℝ → ℝ
  | 0, t => omegaBump (2 * t)
  | k + 1, t => omegaBump (t / 2 ^ k) - omegaBump (2 * t / 2 ^ k)

def kernelPiece (d L e k : ℕ) (v : ℝ) : ℂ :=
  mellinInv constructionVarpi (fun s => gammaQuot d L e s * (omegaCut k s.im : ℂ)) v

def kernelB (d L k : ℕ) : ℝ :=
  min (1 + dyadT k) (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))) /
    (((L : ℝ) + dyadT k) ^ (2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
      (1 + dyadT k) ^ (((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)))

def kernelC (d L k : ℕ) : ℝ :=
  (∑ j : Fin (d / 2), 2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + dyadT k) * Complex.I‖) +
    ((d % 2 : ℕ) : ℝ) * Real.log (1 + dyadT k)

def vDeriv (f : ℝ → ℂ) (v : ℝ) : ℂ := v * deriv f v

end Selberg
