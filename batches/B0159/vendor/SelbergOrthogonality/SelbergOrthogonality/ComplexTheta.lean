module

public import SelbergOrthogonality.Theta
public import SelbergOrthogonality.Definitions
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open Set Real MeasureTheory Filter
open scoped ComplexConjugate

namespace Selberg

theorem mellin_conj {f : ℝ → ℂ} (s : ℂ) :
    mellin (fun t => conj (f t)) (conj s) = conj (mellin f s) := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (t : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]
    exact pi_pos.ne
  change (t : ℂ) ^ (conj s - 1) * conj (f t) = conj ((t : ℂ) ^ (s - 1) * f t)
  rw [map_mul, show conj s - 1 = conj (s - 1) by simp, Complex.cpow_conj _ _ h,
    Complex.conj_ofReal]

theorem mellin_entire_conj_reflect {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ioi 0)) (hd : ExpDecay f) (hs : ThetaConjSymmetry f k) :
    Differentiable ℂ (mellin f) ∧ ∀ z : ℂ, mellin f (k - conj z) = conj (mellin f z) := by
  have hg : ContinuousOn (fun t => conj (f t)) (Ioi 0) := Complex.continuous_conj.comp_continuousOn hf
  have hgd : ExpDecay (fun t => conj (f t)) := by simpa only [ExpDecay, Complex.norm_conj] using hd
  let P : WeakFEPair ℂ :=
    { f := f, g := fun t => conj (f t), k := k, ε := 1, f₀ := 0, g₀ := 0
      hf_int := hf.locallyIntegrableOn measurableSet_Ioi
      hg_int := hg.locallyIntegrableOn measurableSet_Ioi
      hk := hk, hε := one_ne_zero
      h_feq := fun x hx => by simpa using hs x hx
      hf_top := fun r => by simpa using hd.rapid r
      hg_top := fun r => by simpa using hgd.rapid r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨by rw [← show P.f = f from rfl, ← hP.Λ_eq]; exact hP.differentiable_Λ, fun z => ?_⟩
  have he := P.functional_equation (conj z)
  rw [hP.Λ_eq, hP.symm_Λ_eq] at he
  change mellin f (k - conj z) = (1 : ℂ) * mellin (fun t => conj (f t)) (conj z) at he
  simpa only [one_mul, mellin_conj] using he

end Selberg
