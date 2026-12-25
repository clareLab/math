module

public import SelbergOrthogonality.OscillationWindowBounds
public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.Products
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Selberg

def oscillationLogAmplitude (ψ : ℝ → ℝ) (σ u : ℝ) : ℝ := ψ (exp u) * exp (σ*u)

def oscillationLogIntegral (ψ : ℝ → ℝ) (σ q T t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..log 2, (oscillationLogAmplitude ψ σ u : ℂ) *
    phaseUnit (oscillationLogPhase q T t u)

theorem phaseUnit_add (s t : ℝ) : phaseUnit (s+t) = phaseUnit s * phaseUnit t := by
  unfold phaseUnit
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phaseUnit_norm (s : ℝ) : ‖phaseUnit s‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

theorem phaseUnit_cos (s : ℝ) :
    (cos s : ℂ) = (phaseUnit s + phaseUnit (-s)) / 2 := by
  unfold phaseUnit
  rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg]

end Selberg
