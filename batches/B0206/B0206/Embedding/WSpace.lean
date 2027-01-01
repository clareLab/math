module

public import B0206.Statements.Auxiliary
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem isNormFun_zero {N : E → ℝ} (hN : IsNormFun N) : N 0 = 0 := by
  have h := hN.smul 0 0
  rwa [smul_zero, abs_zero, zero_mul] at h

def NormFunSpace (N : E → ℝ) (_ : IsNormFun N) : Type := E

namespace NormFunSpace

variable (N : E → ℝ) (hN : IsNormFun N)

instance : AddCommGroup (NormFunSpace N hN) := inferInstanceAs (AddCommGroup E)

instance : Module ℝ (NormFunSpace N hN) := inferInstanceAs (Module ℝ E)

instance : Norm (NormFunSpace N hN) := ⟨fun x : E => N x⟩

def toSpace : E ≃ₗ[ℝ] NormFunSpace N hN := LinearEquiv.refl ℝ E

theorem norm_toSpace (x : E) : ‖toSpace N hN x‖ = N x := rfl

theorem core : NormedSpace.Core ℝ (NormFunSpace N hN) where
  norm_nonneg x := hN.nonneg (x : E)
  norm_smul c x := by
    rw [Real.norm_eq_abs]
    exact hN.smul c x
  norm_triangle x y := hN.add_le (x : E) y
  norm_eq_zero_iff x := by
    refine ⟨hN.eq_zero x, fun h => ?_⟩
    rw [h]
    exact isNormFun_zero hN

instance : NormedAddCommGroup (NormFunSpace N hN) := NormedAddCommGroup.ofCore (core N hN)

instance : NormedSpace ℝ (NormFunSpace N hN) := NormedSpace.ofCore (core N hN)

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (NormFunSpace N hN) :=
  inferInstanceAs (FiniteDimensional ℝ E)

theorem matrixBound_iff (r s K : ℝ) :
    MatrixBound (NormFunSpace N hN) r s K ↔ MatrixBoundFun N r s K := Iff.rfl

theorem orthoBound_iff (n : ℕ) (K : ℝ) :
    OrthoBound (NormFunSpace N hN) n K ↔ OrthoBoundFun N n K := Iff.rfl

end NormFunSpace

theorem isNormFun_wNorm (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (T : NormedForest)
    {p : ℝ} (hp : 1 < p) : IsNormFun (T.wNorm p) :=
  (hWN T.Family T.normA T.normB (hFC T).1 (hFC T).2.1 p hp).1

end

end B0206.Embedding
