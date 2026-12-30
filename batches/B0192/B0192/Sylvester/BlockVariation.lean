module

public import B0192.Sylvester.RowSeparation
public import B0192.Sylvester.BlockRestriction

public section

namespace B0192

open Matrix

universe u

variable {R : Type u} [Ring R] {U : DivRep R}
  {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {μ ν : Type*} [Fintype μ] [Fintype ν]

omit [Fintype μ] [Fintype ν] in
theorem mul_diagonal_block_mul {S : Type*} [Ring S] (M : Matrix μ (Σ i, κ i) S)
    (N : Matrix (Σ i, κ i) ν S) (i : I) (w : S) :
    M * diagonal (fun j : Σ i, κ i => if j.1 = i then w else 0) * N =
      M.submatrix id (Sigma.mk i) * diagonal (fun _ => w) * N.submatrix (Sigma.mk i) id := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, submatrix_apply, id_eq, ite_true]
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.mul_diagonal, ite_eq_right hj, mul_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem mul_eq_zero_of_block_variation (hu : U.IsUniversal) (hr : IsSylvesterDomain R)
    {E : I → Type*} [∀ i, DivisionRing (E i)] (f : ∀ i, E i →+* U.D)
    (A : Matrix μ (Σ i, κ i) R) (B : Matrix μ (Σ i, κ i) U.D)
    (Y : Matrix μ μ U.D) (X : Matrix (Σ i, κ i) ν U.D)
    (hy : Y * A.map U.map = 0) (hx : A.map U.map * X = 0)
    (hi : ∀ i, IndependentRowsOver (f i) (X.submatrix (Sigma.mk i) id))
    (hv : let g := leftMultiplication U.D
      ∀ i (w : Module.End ℤ U.D), (∀ a, w * g (f i a) = g (f i a) * w) →
        ∃ (δ : R →+ Module.End ℤ U.D) (P : Matrix μ μ (Module.End ℤ U.D))
          (Q : Matrix (Σ i, κ i) (Σ i, κ i) (Module.End ℤ U.D)),
          (∀ a b, δ (a * b) = δ a * g (U.map b) + g (U.map a) * δ b) ∧
          A.map δ = B.map g * diagonal (fun j : Σ i, κ i => if j.1 = i then w else 0) +
            P * (A.map U.map).map g + (A.map U.map).map g * Q) :
    Y * B = 0 := by
  let g := leftMultiplication U.D
  have he (i : I) : (Y * B).submatrix id (Sigma.mk i) = 0 := by
    apply (hi i).eq_zero_of_variation
    intro _ w hw
    obtain ⟨δ, P, Q, hd, ha⟩ := hv i w hw
    have hm := mul_derivation_mul_eq_zero hu hr g δ hd A Y X hy hx
    have hl : Y.map g * (A.map U.map).map g = 0 := by
      rw [← Matrix.map_mul, hy, Matrix.map_zero _ (map_zero g)]
    have hr' : (A.map U.map).map g * X.map g = 0 := by
      rw [← Matrix.map_mul, hx, Matrix.map_zero _ (map_zero g)]
    rw [ha, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc _ _ Q, hl, Matrix.zero_mul,
      add_zero, Matrix.add_mul, Matrix.mul_assoc _ (P * _), Matrix.mul_assoc P, hr',
      Matrix.mul_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, ← Matrix.map_mul,
      mul_diagonal_block_mul] at hm
    exact hm
  ext a ⟨i, b⟩
  exact congrArg (fun M => M a b) (he i)

end B0192
