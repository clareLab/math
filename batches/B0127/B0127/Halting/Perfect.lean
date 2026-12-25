module

public import B0060.Separation.I3
public import B0127.Halting.Tracial
public import B0127.Ultraproduct.NormalizedTrace
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0127

open B0060 B0060.Statements
open scoped ComplexOrder

universe u

variable {n k : ℕ} {G : MIPRE.SynchronousGame (Fin n) (Fin k)}

theorem isSolution_of_faithful (S : MIPRE.CommutingStrategy G) (hS : S.value = 1)
    (hf : ∀ a, S.τ (star a * a) = 0 → a = 0) :
    IsSolution (gameSystem G) (gameAssignment S.P.M) := by
  refine isSolution_gameSystem (fun x a => ⟨S.P.projective x a, S.P.selfAdjoint x a⟩)
    S.P.normalized fun x y a b hμ hD => ?_
  have hz := re_trace_eq_zero_of_value_eq_one S hS hμ hD
  have hnn : 0 ≤ S.τ (S.P.M x a * S.P.M y b) := S.τ.nonneg_mul (S.P.selfAdjoint x a)
    (S.P.projective x a) (S.P.selfAdjoint y b) (S.P.projective y b)
  have hz0 : S.τ (S.P.M x a * S.P.M y b) = 0 := by
    refine Complex.ext hz ?_
    simpa using (Complex.le_def.mp hnn).2.symm
  have hT : S.P.M y b * S.P.M x a = 0 := by
    apply hf
    rw [star_mul, S.P.selfAdjoint, S.P.selfAdjoint]
    calc S.τ (S.P.M x a * S.P.M y b * (S.P.M y b * S.P.M x a))
        = S.τ (S.P.M x a * S.P.M y b * S.P.M x a) := by
          rw [mul_assoc, ← mul_assoc (S.P.M y b), S.P.projective, ← mul_assoc]
      _ = S.τ (S.P.M x a * (S.P.M x a * S.P.M y b)) := by
          rw [S.τ.map_mul_comm, ← mul_assoc]
      _ = 0 := by rw [← mul_assoc, S.P.projective, hz0]
  rw [← S.P.selfAdjoint x a, ← S.P.selfAdjoint y b, ← star_mul, hT, star_zero]

theorem faithful_toCommutingStrategy (S : MIPRE.SyncStrategy G)
    (a : S.toCommutingStrategy.alg) (h : S.toCommutingStrategy.τ (star a * a) = 0) : a = 0 := by
  have h1 : S.toCommutingStrategy.τ (star a * a) =
      ((Fintype.card (Fin S.d) : ℂ))⁻¹ *
        Matrix.trace (show Matrix (Fin S.d) (Fin S.d) ℂ from star a * a) := rfl
  rw [h1, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, Fintype.card_fin] at h
  have h2 : hsNormSq (n := S.d) a = 0 := by
    rcases h with h | h
    · exact absurd h S.d_pos.ne'
    · have e : hsNormSq (n := S.d) a =
          (Matrix.trace (show Matrix (Fin S.d) (Fin S.d) ℂ from star a * a)).re / (S.d : ℝ) := rfl
      rw [e, h, Complex.zero_re, zero_div]
  exact (hsNormSq_eq_zero_iff S.d_pos.ne' a).mp h2

noncomputable def liftMatrix (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] CStarMatrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) ℂ where
  toAlgHom := ((Matrix.reindexAlgEquiv ℂ ℂ Equiv.ulift.symm).toAlgHom :
    Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Matrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) ℂ)
  map_star' M := (Matrix.conjTranspose_reindex _ _ M).symm

theorem finDimModel_liftMatrix {d : ℕ} (hd : 0 < d) :
    finDimModel (CStarMatrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) ℂ) := by
  have : Nonempty (ULift.{u} (Fin d)) := ⟨⟨⟨0, hd⟩⟩⟩
  have hnt : Nontrivial (CStarMatrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) ℂ) :=
    inferInstanceAs (Nontrivial (Matrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) ℂ))
  exact ⟨hnt, LinearEquiv.finiteDimensional (CStarMatrix.ofMatrixₗ (R := ℂ))⟩

theorem solvableIn_finDimModel_of_value_eq_one (S : MIPRE.SyncStrategy G) (hS : S.value = 1) :
    SolvableIn finDimModel.{u} (gameSystem G) := by
  have hp := isSolution_of_faithful S.toCommutingStrategy hS (faithful_toCommutingStrategy S)
  exact ⟨_, inferInstance, finDimModel_liftMatrix.{u} S.d_pos, _,
    isSolution_map (liftMatrix.{u} S.d : _ →+* _) (fun x => map_star (liftMatrix.{u} S.d) x)
      hp⟩

end B0127
