module

public import B0188.ProP.RegularFactorization
public import B0188.ProP.CosetProjection

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {D : Type w} [Group D] [Fintype D] {q a b : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r)) {p : ℕ} [Fact p.Prime] [CharP k p]
  (hc : IsPGroup p C)

omit [CharP k p] in
theorem width_le_of_leftInverse (A : Mat (MonoidAlgebra k D) a b)
    (B : Mat (MonoidAlgebra k D) b a) (h : B * A = 1) : b ≤ a := by
  classical
  have hr := rank_regularMatrix_le B A h.symm
  rw [regularMatrix_one, rank_one, Fintype.card_prod, Fintype.card_fin] at hr
  exact Nat.le_of_mul_le_mul_right hr Fintype.card_pos

include he hc in
theorem exists_cosetBasis_of_innerInverse (M : Mat (MonoidAlgebra k D) b (b * q))
    (I : Mat (MonoidAlgebra k D) (b * q) b) (hi : M * I = 1)
    (T : Mat (MonoidAlgebra k C) b a) (J : Mat (MonoidAlgebra k D) (a * q) (b * q))
    (ht : M * cosetMatrix f r T = 0) (hj : cosetMatrix f r T * J = 1 - I * M)
    (B : Mat (MonoidAlgebra k C) a b) (hb : T * B * T = T) :
    ∃ (m : ℕ) (Y : Mat (MonoidAlgebra k C) b m) (W : Mat (MonoidAlgebra k D) (m * q) b),
      m * q = b ∧ M * cosetMatrix f r Y * W = 1 ∧ W * (M * cosetMatrix f r Y) = 1 := by
  let A := 1 - T * B
  have ha : A * A = A := by
    unfold A
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hb, sub_self, Matrix.zero_mul, sub_zero]
  obtain ⟨m, Y, Z, hy, hz⟩ := exists_factorization_of_idempotent hc A ha
  have hm : M * cosetMatrix f r A = M := by
    unfold A
    rw [cosetMatrix_sub, cosetMatrix_one f r he, cosetMatrix_mul f r he, Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc, ht, Matrix.zero_mul, sub_zero]
  have hzt : cosetMatrix f r Z * cosetMatrix f r T = 0 := by
    have hza : Z * A = Z := by rw [hy, ← Matrix.mul_assoc, hz, Matrix.one_mul]
    have hzero : Z * T = 0 := by
      rw [← hza, Matrix.mul_assoc]
      unfold A
      rw [Matrix.sub_mul, Matrix.one_mul, hb, sub_self, Matrix.mul_zero]
    rw [← cosetMatrix_mul f r he, hzero]
    ext
    rfl
  have heq : cosetMatrix f r Z * I * M = cosetMatrix f r Z := by
    have h := congrArg (cosetMatrix f r Z * ·) hj
    rw [← Matrix.mul_assoc, hzt, Matrix.zero_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hl : M * cosetMatrix f r Y * (cosetMatrix f r Z * I) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cosetMatrix f r Y), ← cosetMatrix_mul f r he,
      ← hy, ← Matrix.mul_assoc, hm, hi]
  have hr : cosetMatrix f r Z * I * (M * cosetMatrix f r Y) = 1 := by
    rw [← Matrix.mul_assoc, heq, ← cosetMatrix_mul f r he, hz, cosetMatrix_one f r he]
  exact ⟨m, Y, _, le_antisymm (width_le_of_leftInverse _ _ hr)
    (width_le_of_leftInverse _ _ hl), hl, hr⟩

end B0188
