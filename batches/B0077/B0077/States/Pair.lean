module

public import B0077.States.Complement
public import B0077.Spectral.Uhlmann

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Reindex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
theorem trace_submatrix_equiv (e : m ≃ n) (X : Matrix n n ℂ) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => X i i)

theorem affinity_submatrix (e : m ≃ n) {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    affinity (hX.submatrix e) (hY.submatrix e) = affinity hX hY := by
  rw [affinity_eq_re_trace, affinity_eq_re_trace, cfc_submatrix e hX, cfc_submatrix e hY,
    submatrix_mul_equiv, trace_submatrix_equiv]

end Reindex

section Combination

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

omit [Fintype ι] in
theorem matricization_add (u v : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    matricization (u + v) A = matricization u A + matricization v A :=
  rfl

omit [Fintype ι] in
theorem matricization_smul (c : ℂ) (u : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    matricization (c • u) A = c • matricization u A :=
  rfl

theorem reducedState_add_smul (a b : ℂ) (u v : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    reducedState (a • u + b • v) A =
      (star a * a) • reducedState u A + (star b * b) • reducedState v A +
        (a * star b) • (matricization u A * (matricization v A)ᴴ) +
          (star a * b) • (matricization v A * (matricization u A)ᴴ) := by
  simp only [reducedState_eq_mul_conjTranspose, matricization_add, matricization_smul,
    conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
  rw [mul_comm (star b) a]
  abel

theorem reducedState_compl_eq (v : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    reducedState v Aᶜ = (((matricization v A)ᴴ * matricization v A)ᵀ).submatrix
      (subtypeConfigEquiv (D := D) (fun _ => Finset.mem_compl))
      (subtypeConfigEquiv (D := D) (fun _ => Finset.mem_compl)) := by
  rw [reducedState_eq_mul_conjTranspose, matricization_compl, conjTranspose_submatrix,
    submatrix_mul_equiv, transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]

end Combination

end B0077
