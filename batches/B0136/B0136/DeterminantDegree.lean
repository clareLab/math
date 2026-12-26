module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace B0136

open MvPolynomial Finset

theorem totalDegree_det_le {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι (MvPolynomial σ R)) (d : ι → ℕ) (h : ∀ i j, (M i j).totalDegree ≤ d i) :
    M.det.totalDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ => ?_
  have hp : (∏ i, M (τ i) i).totalDegree ≤ ∑ i, d i := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, d (τ i) := Finset.sum_le_sum fun i _ => h _ _
      _ = ∑ i, d i := Equiv.sum_comp τ d
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul]
    exact hp
  · rw [hs, Units.neg_smul, one_smul, totalDegree_neg]
    exact hp

end B0136
