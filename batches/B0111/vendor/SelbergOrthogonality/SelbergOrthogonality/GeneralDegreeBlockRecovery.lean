module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SelbergOrthogonality.GeneralDegreeEstimates
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter

namespace Selberg

def degreeDyadicInterval (j : ℕ) : Finset ℕ := Ico (2^j) (2^(j+1))

theorem degreeDyadic_series {F : ℕ → ℂ} (h₀ : F 0 = 0) (hF : Summable F) :
    HasSum (fun j : ℕ => ∑ m ∈ degreeDyadicInterval j, F m) (∑' m : ℕ, F m) := by
  let P := {m : ℕ // m ≠ 0}
  let q (m : P) := Nat.log 2 m.val
  have hP : Summable (fun m : P => F m) := hF.subtype _
  have hsum : (∑' m : P, F m) = ∑' m : ℕ, F m := by
    change (∑' m : {m : ℕ | m ≠ 0}, F m) = _
    rw [_root_.tsum_subtype]
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · simp [hm,h₀]
    · simp [hm]
  have h := hP.hasSum.tsum_fiberwise q
  rw [hsum] at h
  refine h.congr_fun (fun j => ?_)
  let e : (q ⁻¹' {j}) ≃ ↥(degreeDyadicInterval j) :=
    { toFun := fun m => ⟨m.val.val, by
        have he : Nat.log 2 m.val.val = j := m.property
        exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by decide, m.val.property⟩)).mp he)⟩
      invFun := fun m =>
        let hm := mem_Ico.mp m.property
        have hm₀ : m.val ≠ 0 := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le hm.1 |>.ne'
        ⟨⟨m,hm₀⟩, Nat.log_eq_of_pow_le_of_lt_pow hm.1 hm.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Finset.tsum_subtype' (degreeDyadicInterval j) F).symm.trans (e.tsum_eq (fun m => F m.val)).symm

end Selberg
