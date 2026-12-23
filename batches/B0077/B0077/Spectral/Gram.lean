module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section

namespace B0077

open InnerProductSpace

theorem norm_det_sq_le_prod_sum_norm_sq {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) :
    ‖W.det‖ ^ 2 ≤ ∏ i, ∑ k, ‖W i k‖ ^ 2 := by
  let v : Fin r → EuclideanSpace ℂ (Fin r) := fun i => WithLp.toLp 2 (W i)
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = Fintype.card (Fin r) := by simp
  let b := gramSchmidtOrthonormalBasis h v
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  have hdet : W.det = e.toBasis.det v := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have hmul : e.toBasis.det v = e.toBasis.det b.toBasis * b.toBasis.det v := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  have hb : b.toBasis.det v = ∏ i, inner ℂ (b i) (v i) := gramSchmidtOrthonormalBasis_det h v
  rw [hdet, hmul, norm_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.det_to_matrix_orthonormalBasis, one_mul, hb, norm_prod, ← Finset.prod_pow]
  gcongr with i
  calc ‖inner ℂ (b i) (v i)‖ ^ 2 ≤ ‖v i‖ ^ 2 := by
        gcongr
        simpa [b.orthonormal.1 i] using norm_inner_le_norm (𝕜 := ℂ) (b i) (v i)
    _ = ∑ k, ‖W i k‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end B0077
