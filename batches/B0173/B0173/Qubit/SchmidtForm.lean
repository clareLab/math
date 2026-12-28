module

public import B0173.Qubit.BiasedPairOperator
public import B0173.Qubit.ProductRange
public import B0173.Matrix.SpectralTrace

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

theorem kronecker_mulVec_apply (U V : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 × Fin 2 → ℂ)
    (a b : Fin 2) : ((U ⊗ₖ V) *ᵥ u) (a, b) = (U * coefficientMatrix u * Vᵀ) a b := by
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    transpose_apply, Finset.sum_mul]
  simp only [coefficientMatrix]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem rotationMatrix_mul_conjTranspose : rotationMatrix * rotationMatrixᴴ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem conjTranspose_mul_rotationMatrix : rotationMatrixᴴ * rotationMatrix = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem conjTranspose_transpose_eq (Z : Matrix (Fin 2) (Fin 2) ℂ) : (Zᵀ)ᴴ = (Zᴴ)ᵀ := by
  ext a b
  simp [conjTranspose_apply, transpose_apply]

theorem exists_schmidt {u : Fin 2 × Fin 2 → ℂ} (hu : (coefficientMatrix u).det ≠ 0) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * V = 1 ∧ 0 < a ∧ 0 < b ∧ (U ⊗ₖ V) *ᵥ u = -biasedVector a b := by
  set X := coefficientMatrix u with hX
  have hinj : Function.Injective X.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det X).2
      (isUnit_iff_ne_zero.2 hu))
  have hG := PosDef.conjTranspose_mul_self X hinj
  have hH := hG.1
  set Z : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    with hZ
  have hZ1 : Zᴴ * Z = 1 := conjTranspose_mul_unitary _
  have hZ2 : Z * Zᴴ = 1 := unitary_mul_conjTranspose _
  have hspec : Xᴴ * X = Z * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Zᴴ :=
    eq_diagonal_eigenvalues hH
  set σ : Fin 2 → ℝ := fun k => Real.sqrt (hH.eigenvalues k) with hσ
  have hσpos : ∀ k, 0 < σ k := fun k => Real.sqrt_pos.2 (hG.eigenvalues_pos k)
  have hσsq : ∀ k, σ k * σ k = hH.eigenvalues k := fun k =>
    Real.mul_self_sqrt (hG.eigenvalues_pos k).le
  set D : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun k => (((σ k)⁻¹ : ℝ) : ℂ)) with hD
  set S : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun k => ((σ k : ℝ) : ℂ)) with hS
  have hDS : D * S = 1 := by
    rw [hD, hS, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hσpos k).ne', Complex.ofReal_one]
  have hDH : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  have hDLD : D * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * D = 1 := by
    rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    simp only [Function.comp_apply]
    rw [← hσsq k]
    push_cast
    field_simp [(hσpos k).ne']
    rfl
  generalize (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix _ _ ℂ) = Λ at hspec hDLD
  obtain ⟨W, hW⟩ : ∃ W, W = X * Z * D := ⟨_, rfl⟩
  have hWW : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_mul, hDH]
    calc D * (Zᴴ * Xᴴ) * (X * Z * D) = D * (Zᴴ * (Xᴴ * X) * Z) * D := by
          simp only [Matrix.mul_assoc]
      _ = D * ((Zᴴ * Z) * Λ * (Zᴴ * Z)) * D := by
          rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = D * Λ * D := by rw [hZ1, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := hDLD
  have hWW' : W * Wᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hWW
  have hXW : Wᴴ * X * Z = S := by
    have hXe : X = W * S * Zᴴ := by
      rw [hW]
      calc X = X * (Z * (D * S) * Zᴴ) := by rw [hDS, Matrix.mul_one, hZ2, Matrix.mul_one]
        _ = X * Z * D * S * Zᴴ := by simp only [Matrix.mul_assoc]
    calc Wᴴ * X * Z = Wᴴ * (W * S * Zᴴ) * Z := by rw [← hXe]
      _ = (Wᴴ * W) * S * (Zᴴ * Z) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hWW, hZ1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨rotationMatrix * Wᴴ, Zᵀ, σ 0, σ 1, ?_, ?_, ?_, ?_, hσpos 0, hσpos 1, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc rotationMatrix * Wᴴ * (W * rotationMatrixᴴ) =
        rotationMatrix * (Wᴴ * W) * rotationMatrixᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWW, Matrix.mul_one, rotationMatrix_mul_conjTranspose]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc W * rotationMatrixᴴ * (rotationMatrix * Wᴴ) =
        W * (rotationMatrixᴴ * rotationMatrix) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [conjTranspose_mul_rotationMatrix, Matrix.mul_one, hWW']
  · rw [conjTranspose_transpose_eq, ← transpose_mul, hZ1, transpose_one]
  · rw [conjTranspose_transpose_eq, ← transpose_mul, hZ2, transpose_one]
  · have hUXV : rotationMatrix * Wᴴ * X * (Zᵀ)ᵀ = rotationMatrix * S := by
      rw [transpose_transpose]
      calc rotationMatrix * Wᴴ * X * Z = rotationMatrix * (Wᴴ * X * Z) := by
            simp only [Matrix.mul_assoc]
        _ = rotationMatrix * S := by rw [hXW]
    funext ⟨a, b⟩
    rw [kronecker_mulVec_apply, ← hX, hUXV, hS]
    fin_cases a <;> fin_cases b <;>
      simp [rotationMatrix, biasedVector, Matrix.mul_apply, diagonal_apply]

theorem kronecker_mul_vecMulVec_mul {U V : Matrix (Fin 2) (Fin 2) ℂ} {u : Fin 2 × Fin 2 → ℂ}
    {a b : ℝ} (h : (U ⊗ₖ V) *ᵥ u = -biasedVector a b) :
    (U ⊗ₖ V) * vecMulVec u (star u) * (U ⊗ₖ V)ᴴ =
      vecMulVec (biasedVector a b) (star (biasedVector a b)) := by
  rw [← vecMulVec_star_mulVec, h, star_neg, neg_vecMulVec, vecMulVec_neg, neg_neg]

end

end B0173
