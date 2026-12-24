module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Divisible
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib
public import SelbergDefinitions.Automorphic.Measure.Iwasawa

@[expose] public section

noncomputable section
open Matrix Finset

namespace Selberg.Automorphic.JPSS
open Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

variable {m : ℕ}
section unip
variable (R : Type*) [CommRing R] (m : ℕ)

def unipSub : Subgroup (GL (Fin m) R) := by
  have diag_mul_of_upper {A B : Matrix (Fin m) (Fin m) R} (hA : A.IsUpperTriangular)
      (hB : B.IsUpperTriangular) (i : Fin m) : (A * B) i i = A i i * B i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hA h, zero_mul]
      · rw [hB h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact {
    carrier := {γ | (γ : Matrix (Fin m) (Fin m) R).IsUpperTriangular ∧
      ∀ i, (γ : Matrix (Fin m) (Fin m) R) i i = 1}
    mul_mem' {a b} ha hb := by
      refine ⟨?_, fun i => ?_⟩
      · rw [Units.val_mul]
        exact ha.1.mul hb.1
      · rw [Units.val_mul, diag_mul_of_upper ha.1 hb.1, ha.2, hb.2, one_mul]
    one_mem' := ⟨Matrix.blockTriangular_one, fun i => by simp⟩
    inv_mem' {a} ha := by
      have hinv : ((a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).IsUpperTriangular := by
        rw [Matrix.coe_units_inv]
        exact Matrix.blockTriangular_inv_of_blockTriangular ha.1
      refine ⟨hinv, fun i => ?_⟩
      have h := diag_mul_of_upper ha.1 hinv i
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq, ha.2, one_mul] at h
      exact h.symm }

variable {R m}
end unip
end Selberg.Automorphic.JPSS
