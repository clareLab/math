module

public import B0206.Base.Carnot.Coordinates
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public section

namespace B0206.Base

namespace Stratification

open Finset

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable abbrev horizontalRank : ℕ := Module.finrank ℝ (σ.layer 1)

theorem exists_orthonormal_basis : ∃ b : Module.Basis (Fin σ.horizontalRank) ℝ (σ.layer 1),
    ∀ i j, σ.inner (b i) (b j) = if i = j then 1 else 0 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 σ.inner_isSymm)
  have hpos : ∀ i, 0 < σ.inner (v i) (v i) := fun i => σ.inner_pos _ (v.ne_zero i)
  have hunit : ∀ i, IsUnit (Real.sqrt (σ.inner (v i) (v i)))⁻¹ := fun i =>
    (inv_pos.2 (Real.sqrt_pos.2 (hpos i))).ne'.isUnit
  refine ⟨v.isUnitSMul hunit, fun i j => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, LinearMap.map_smul₂,
    map_smul, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hs := Real.mul_self_sqrt (hpos i).le
    rw [← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ (hpos i).ne']
  · rw [hv hij, mul_zero, mul_zero]

noncomputable def horizontalBasis : Module.Basis (Fin σ.horizontalRank) ℝ (σ.layer 1) :=
  Classical.choose σ.exists_orthonormal_basis

theorem inner_horizontalBasis (i j : Fin σ.horizontalRank) :
    σ.inner (σ.horizontalBasis i) (σ.horizontalBasis j) = if i = j then 1 else 0 :=
  Classical.choose_spec σ.exists_orthonormal_basis i j

noncomputable def horizontalEquiv :
    EuclideanSpace ℝ (Fin σ.horizontalRank) ≃ₗ[ℝ] σ.layer 1 :=
  (EuclideanSpace.equiv (Fin σ.horizontalRank) ℝ).toLinearEquiv.trans
    σ.horizontalBasis.equivFun.symm

theorem horizontalEquiv_apply (a : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.horizontalEquiv a = ∑ i, a i • σ.horizontalBasis i := by
  simp [horizontalEquiv, Module.Basis.equivFun_symm_apply]

theorem inner_horizontalEquiv_horizontalBasis (a : EuclideanSpace ℝ (Fin σ.horizontalRank))
    (j : Fin σ.horizontalRank) : σ.inner (σ.horizontalEquiv a) (σ.horizontalBasis j) = a j := by
  rw [horizontalEquiv_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, inner_horizontalBasis, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem inner_horizontalEquiv (a b : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.inner (σ.horizontalEquiv a) (σ.horizontalEquiv b) = ∑ i, a i * b i := by
  conv_lhs => rw [σ.horizontalEquiv_apply b]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, inner_horizontalEquiv_horizontalBasis]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem sqrt_inner_horizontalEquiv (a : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    Real.sqrt (σ.inner (σ.horizontalEquiv a) (σ.horizontalEquiv a)) = ‖a‖ := by
  rw [σ.inner_horizontalEquiv, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

end Stratification

end B0206.Base
