module

public import B0188.ProP.CosetSplitting

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {D : Type w} [Group D] [Fintype D] {q a b : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r)) {p : ℕ} [Fact p.Prime] [CharP k p]
  (hc : IsPGroup p C)

include hc in
theorem exists_outerInverse (A : Mat (MonoidAlgebra k C) a b) :
    ∃ B : Mat (MonoidAlgebra k C) b a, B * A * B = B ∧
      (A - A * B * A).map (mapDomainAlgHom k k (1 : C →* Unit)) = 0 := by
  let φ := mapDomainAlgHom k k (1 : C →* Unit)
  obtain ⟨i, j, hu⟩ := exists_isUnit_submatrix hc A le_rfl
  obtain ⟨L, R, hl⟩ := exists_mul_eq_one_of_submatrix A i j hu
  refine ⟨R * L, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A, ← Matrix.mul_assoc L, hl,
      Matrix.one_mul]
  have hm : L.map φ * (A.map φ * R.map φ) = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hl, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hh := mul_eq_of_rank_le (A.map φ) _ _ hm (by rw [Fintype.card_unit, mul_one]; exact le_rfl)
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, sub_eq_zero,
    ← Matrix.mul_assoc]
  exact hh.symm

include he hc in
theorem exists_innerInverse_of_augmentation
    (hd : ∀ T : Mat (MonoidAlgebra k C) a b,
      T.map (mapDomainAlgHom k k (1 : C →* Unit)) = 0 →
      ∀ J, cosetMatrix f r T * J * cosetMatrix f r T = cosetMatrix f r T → T = 0)
    (A : Mat (MonoidAlgebra k C) a b) (J)
    (hj : cosetMatrix f r A * J * cosetMatrix f r A = cosetMatrix f r A) :
    ∃ B, A * B * A = A := by
  obtain ⟨B, hb, hz⟩ := exists_outerInverse hc A
  refine ⟨B, (sub_eq_zero.mp (hd _ hz J ?_)).symm⟩
  let X := cosetMatrix f r A
  let Y := cosetMatrix f r B
  have hy : Y * X * Y = Y := by
    unfold X Y
    rw [← cosetMatrix_mul f r he, ← cosetMatrix_mul f r he, hb]
  rw [cosetMatrix_sub, cosetMatrix_mul f r he, cosetMatrix_mul f r he]
  change (X - X * Y * X) * J * (X - X * Y * X) = X - X * Y * X
  have h₁ : (X - X * Y * X) * J * X = X - X * Y * X := by
    rw [Matrix.sub_mul, Matrix.sub_mul, hj, Matrix.mul_assoc (X * Y), Matrix.mul_assoc (X * Y),
      hj]
  have h₂ : (X - X * Y * X) * Y = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hy, sub_self]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, h₂, Matrix.zero_mul, sub_zero]

end B0188
