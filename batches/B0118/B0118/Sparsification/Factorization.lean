module

public import B0118.SwapEnergy.VertexBound

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem sum_laplacian_mul_swapEnergy (b : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → Fin p) → ℂ) :
    ∑ i, ∑ j, laplacian b i j * swapEnergy p ψ i j =
      -∑ i, ∑ j, b i j * swapEnergy p ψ i j := by
  have h : ∀ i, ∑ j, laplacian b i j * swapEnergy p ψ i j =
      -∑ j, b i j * swapEnergy p ψ i j := by
    intro i
    simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, swapEnergy_self,
      mul_zero, zero_sub]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_neg_distrib]

theorem sum_mul_transpose_mul_swapEnergy (R : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin p) → ℂ) :
    ∑ i, ∑ j, (R * Rᵀ) i j * swapEnergy p ψ i j =
      ∑ k, ∑ i, ∑ j, R i k * R j k * swapEnergy p ψ i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  calc ∑ i, ∑ j, ∑ k, R i k * R j k * swapEnergy p ψ i j
      = ∑ i, ∑ k, ∑ j, R i k * R j k * swapEnergy p ψ i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem neg_sum_mul_swapEnergy_le (hp : 2 ≤ p) (b R : Matrix (Fin n) (Fin n) ℝ)
    (hR : laplacian b = R * Rᵀ) (hR1 : ∀ k, ∑ i, R i k = 0) (ψ : (Fin n → Fin p) → ℂ) :
    -∑ i, ∑ j, b i j * swapEnergy p ψ i j ≤
      p * ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k := by
  rw [← sum_laplacian_mul_swapEnergy, hR, sum_mul_transpose_mul_swapEnergy]
  calc ∑ k, ∑ i, ∑ j, R i k * R j k * swapEnergy p ψ i j
      ≤ ∑ k, (p : ℝ) * ∑ i, swapEnergy p ψ i k * R i k ^ 2 :=
        Finset.sum_le_sum fun k _ =>
          quadratic_le_vertex_weighted (Fin n) p hp ψ k (fun i => R i k) (hR1 k)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end

end B0118
