module

public import B0188.ProP.CosetColumn

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {D : Type w} [Group D]
  [Finite D] {q a b c : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r))

include he in
theorem cosetMatrix_one :
    cosetMatrix f r (1 : Mat (MonoidAlgebra k C) a a) = 1 := by
  classical
  have : Finite C := Finite.of_surjective _ he.surjective
  let _ := Fintype.ofFinite C
  apply regularMatrix_injective
  rw [regularMatrix_coset f r he, regularMatrix_one, regularMatrix_one]
  ext i l
  simp [Matrix.one_apply]

theorem cosetMatrix_sub (A B : Mat (MonoidAlgebra k C) a b) :
    cosetMatrix f r (A - B) = cosetMatrix f r A - cosetMatrix f r B := by
  ext
  rfl

include he in
theorem exists_cosetMatrix_column (j : Fin q) (L : Mat (MonoidAlgebra k D) (a * q) c) :
    ∃ T : Mat (MonoidAlgebra k C) a c,
      (cosetMatrix f r T).submatrix id (fun l => finProdFinEquiv (l, j)) = L := by
  have : Finite C := Finite.of_surjective _ he.surjective
  choose x hx using fun (i : Fin a) (l : Fin c) => exists_cosetColumn f r he j
    (fun s => L (finProdFinEquiv (i, s)) l)
  refine ⟨Matrix.of x, Matrix.ext fun i l => ?_⟩
  obtain ⟨⟨t, s⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Matrix.submatrix_apply, id_eq, cosetMatrix_apply]
  exact hx t l s

include he in
theorem exists_cosetMatrix_kernel (j : Fin q) (M : Mat (MonoidAlgebra k D) b (b * q))
    (hid : M.submatrix id (fun l : Fin b => finProdFinEquiv (l, j)) = 1)
    (hk : ∀ (c : ℕ) (Z : Mat (MonoidAlgebra k C) b c),
      let L := M * cosetMatrix f r Z
      L.submatrix id (fun l : Fin c => finProdFinEquiv (l, j)) = 0 → L = 0) :
    ∃ (T : Mat (MonoidAlgebra k C) b (b * q))
      (J : Mat (MonoidAlgebra k D) (b * q * q) (b * q))
      (I : Mat (MonoidAlgebra k D) (b * q) b),
      M * I = 1 ∧ M * cosetMatrix f r T = 0 ∧ cosetMatrix f r T * J = 1 - I * M := by
  let I := (1 : Mat (MonoidAlgebra k D) (b * q) (b * q)).submatrix id
    (fun l : Fin b => finProdFinEquiv (l, j))
  have hi : M * I = 1 := by
    change (M * (1 : Mat (MonoidAlgebra k D) (b * q) (b * q))).submatrix id
      (fun l : Fin b => finProdFinEquiv (l, j)) = 1
    rw [Matrix.mul_one, hid]
  obtain ⟨T, ht⟩ := exists_cosetMatrix_column f r he j (1 - I * M)
  let J := (1 : Mat (MonoidAlgebra k D) (b * q * q) (b * q * q)).submatrix id
    (fun l : Fin (b * q) => finProdFinEquiv (l, j))
  refine ⟨T, J, I, hi, hk _ T ?_, ?_⟩
  · change M * (cosetMatrix f r T).submatrix id (fun l => finProdFinEquiv (l, j)) = 0
    rw [ht, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hi, Matrix.one_mul, sub_self]
  · change (cosetMatrix f r T * (1 : Mat (MonoidAlgebra k D) (b * q * q)
      (b * q * q))).submatrix id (fun l : Fin (b * q) => finProdFinEquiv (l, j)) = _
    rw [Matrix.mul_one, ht]

end B0188
