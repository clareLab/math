module

public import B0188.ProP.AugmentationKernel

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {D : Type w} [Group D] [Fintype D] {q a b c : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r))

include he in
omit [Fintype C] in
theorem cosetMatrix_injective :
    Function.Injective (cosetMatrix (R := k) (a := a) (c := b) f r) := by
  intro A B h
  obtain ⟨⟨j, _⟩, _⟩ := he.surjective 1
  refine Matrix.ext fun i l => cosetColumn_injective f r he j ?_
  funext t
  dsimp only
  rw [← cosetMatrix_apply, ← cosetMatrix_apply, h]

include he in
theorem exists_mul_of_cosetMatrix (A : Mat (MonoidAlgebra k C) a b)
    (B : Mat (MonoidAlgebra k C) a c) (X : Mat (MonoidAlgebra k D) (b * q) (c * q))
    (h : cosetMatrix f r A * X = cosetMatrix f r B) : ∃ Y, A * Y = B := by
  obtain ⟨⟨j, _⟩, _⟩ := he.surjective 1
  let s := fun l : Fin c => finProdFinEquiv (l, j)
  obtain ⟨Y, hy⟩ := exists_cosetMatrix_column f r he j (X.submatrix id s)
  have heq : (cosetMatrix f r (A * Y)).submatrix id s = (cosetMatrix f r B).submatrix id s := by
    rw [cosetMatrix_mul f r he, ← h]
    exact congrArg (cosetMatrix f r A * ·) hy
  refine ⟨Y, Matrix.ext fun i l => cosetColumn_injective f r he j ?_⟩
  funext t
  dsimp only
  rw [← cosetMatrix_apply, ← cosetMatrix_apply]
  exact congrFun (congrFun heq (finProdFinEquiv (i, t))) l

end B0188

namespace B0188

open Matrix MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [CommGroup C] [Fintype C]
  {D : Type w} [CommGroup D] [Fintype D] {q a b : ℕ} (f : D →* C) (r : Fin q → C)
  {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fintype C] [CharP k p] in
theorem cosetMatrix_smul_sub_one (A : Mat (MonoidAlgebra k C) a b) (d : D) :
    cosetMatrix f r ((single (f d) (1 : k) - 1) • A) =
      (single d (1 : k) - 1) • cosetMatrix f r A := by
  rw [sub_smul, one_smul, cosetMatrix_sub, sub_smul, one_smul]
  congr 1
  refine Matrix.ext fun i j => coeff_injective ?_
  ext g
  simp only [cosetMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, coeff_cosetEntry,
    coeff_single_mul_apply, map_mul, map_inv, one_mul]
  congr 1
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem eq_zero_of_smul_innerInverse (hd : IsPGroup p D)
    (A : Mat (MonoidAlgebra k D) a b) (J : Mat (MonoidAlgebra k D) b a)
    (hj : A * J * A = A) (y : MonoidAlgebra k D) (hy : y ≠ 0) (hz : y • A = 0) : A = 0 := by
  by_cases h : 1 ≤ augmentationRank A
  · obtain ⟨i, j, hu⟩ := exists_isUnit_submatrix hd A h
    obtain ⟨L, R, he⟩ := exists_mul_eq_one_of_submatrix A i j hu
    have hh : y • (1 : Mat (MonoidAlgebra k D) 1 1) = 0 := by
      rw [← he, ← Matrix.mul_smul, ← Matrix.smul_mul, hz, Matrix.zero_mul, Matrix.mul_zero]
    exact absurd (by simpa using congrFun (congrFun hh 0) 0 : y = 0) hy
  have hr := rank_eq_of_innerInverse hd A J hj
  rw [show augmentationRank A = 0 by omega, zero_mul] at hr
  have he : LinearMap.range (regularMatrix A).mulVecLin = ⊥ := by
    refine Submodule.eq_of_le_of_finrank_le bot_le ?_ |>.symm
    exact hr.le.trans (Nat.zero_le _)
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le (0 : Mat (MonoidAlgebra k D) a b) A
    (by rw [he]; exact bot_le)
  exact hx.symm.trans (Matrix.zero_mul _)

end B0188
