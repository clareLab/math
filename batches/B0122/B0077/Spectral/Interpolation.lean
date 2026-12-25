module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0077

open Matrix Polynomial

section Calculus

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

theorem cfc_eq_conj (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.cfc f = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
  rfl

theorem eigenvectorUnitary_conjTranspose_mul (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2

theorem eigenvectorUnitary_mul_conjTranspose (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

theorem cfc_mul_cfc (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  rw [cfc_eq_conj, cfc_eq_conj, cfc_eq_conj]
  set U := (hA.eigenvectorUnitary : Matrix n n ℂ)
  calc U * diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) * Uᴴ *
        (U * diagonal (fun k => (g (hA.eigenvalues k) : ℂ)) * Uᴴ)
      = U * diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) * (Uᴴ * U) *
        diagonal (fun k => (g (hA.eigenvalues k) : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [eigenvectorUnitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc U,
          diagonal_mul_diagonal]
        push_cast
        rfl

theorem IsHermitian.isHermitian_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) : (hA.cfc f).IsHermitian := by
  rw [cfc_eq_conj]
  exact isHermitian_mul_mul_conjTranspose _
    (isHermitian_diagonal_of_self_adjoint _ (by ext k; simp))

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ k, (f (hA.eigenvalues k) : ℂ) := by
  rw [cfc_eq_conj, trace_mul_cycle, eigenvectorUnitary_conjTranspose_mul, Matrix.one_mul,
    trace_diagonal]

theorem cfc_congr_eigenvalues (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ k, f (hA.eigenvalues k) = g (hA.eigenvalues k)) : hA.cfc f = hA.cfc g := by
  rw [cfc_eq_conj, cfc_eq_conj]
  simp only [h]

theorem cfc_id_eq (hA : A.IsHermitian) : hA.cfc (fun x => x) = A :=
  hA.spectral_theorem.symm

theorem IsHermitian.cfc_sum (hA : A.IsHermitian) {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) :
    hA.cfc (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, hA.cfc (F i) := by
  simp only [cfc_eq_conj, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext j k
  simp only [diagonal_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem IsHermitian.cfc_const_mul (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    hA.cfc (fun x => c * f x) = c • hA.cfc f := by
  rw [cfc_eq_conj, cfc_eq_conj, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext j k
  simp only [diagonal_apply, Matrix.smul_apply]
  split_ifs <;> simp [Complex.real_smul]

theorem IsHermitian.cfc_pow (hA : A.IsHermitian) (k : ℕ) : hA.cfc (fun x => x ^ k) = A ^ k := by
  induction k with
  | zero =>
    rw [cfc_eq_conj, pow_zero]
    simp only [pow_zero, Complex.ofReal_one]
    rw [diagonal_one, Matrix.mul_one, eigenvectorUnitary_mul_conjTranspose]
  | succ k ih =>
    rw [pow_succ, ← ih]
    calc hA.cfc (fun x => x ^ (k + 1)) = hA.cfc (fun x => x ^ k * x) := by simp only [pow_succ]
      _ = hA.cfc (fun x => x ^ k) * hA.cfc (fun x => x) := (cfc_mul_cfc hA _ _).symm
      _ = hA.cfc (fun x => x ^ k) * A := by rw [cfc_id_eq hA]

theorem cfc_eval (hA : A.IsHermitian) (p : ℝ[X]) :
    hA.cfc (fun x => p.eval x) = aeval A p := by
  rw [aeval_eq_sum_range]
  simp only [eval_eq_sum_range]
  rw [IsHermitian.cfc_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsHermitian.cfc_const_mul, IsHermitian.cfc_pow]

end Calculus

theorem exists_polynomial_eval_eq (s : Finset ℝ) (f : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ x ∈ s, p.eval x = f x :=
  ⟨Lagrange.interpolate s id f, fun _ hx =>
    Lagrange.eval_interpolate_at_node (r := f) (fun _ _ _ _ h => h) hx⟩

section AlgHom

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem cfc_eq_aeval (s : Finset ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hs : ∀ k, hA.eigenvalues k ∈ s) {f : ℝ → ℝ} {p : ℝ[X]} (hp : ∀ x ∈ s, p.eval x = f x) :
    hA.cfc f = aeval A p := by
  rw [← cfc_eval hA]
  exact cfc_congr_eigenvalues hA fun k => (hp _ (hs k)).symm

theorem IsHermitian.cfc_map_algHom (Φ : Matrix n n ℂ →ₐ[ℝ] Matrix m m ℂ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hΦ : (Φ A).IsHermitian) (f : ℝ → ℝ) :
    hΦ.cfc f = Φ (hA.cfc f) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hΦ.eigenvalues) f
  rw [cfc_eq_aeval _ hA (fun k => by simp) hp, cfc_eq_aeval _ hΦ (fun k => by simp) hp,
    aeval_algHom_apply]

theorem cfc_transpose {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.transpose.cfc f = (hA.cfc f)ᵀ := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hA.transpose.eigenvalues) f
  rw [cfc_eq_aeval _ hA (fun k => by simp) hp, cfc_eq_aeval _ hA.transpose (fun k => by simp) hp,
    aeval_eq_sum_range, aeval_eq_sum_range, transpose_sum]
  simp only [transpose_smul, transpose_pow]

theorem cfc_submatrix (e : m ≃ n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : (A.submatrix e e).IsHermitian) (f : ℝ → ℝ) :
    hB.cfc f = (hA.cfc f).submatrix e e := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues) f
  rw [cfc_eq_aeval _ hA (fun k => by simp) hp, cfc_eq_aeval _ hB (fun k => by simp) hp]
  have hΦ : A.submatrix e e = reindexAlgEquiv ℝ ℂ e.symm A := by
    simp [coe_reindexAlgEquiv, reindex_apply]
  rw [hΦ, aeval_algHom_apply]
  simp [coe_reindexAlgEquiv, reindex_apply]

theorem sum_eigenvalues_eq_re_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hA.eigenvalues k) = ((hA.cfc f).trace).re := by
  rw [IsHermitian.trace_cfc, Complex.re_sum]
  simp

theorem sum_eigenvalues_submatrix (e : m ≃ n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : (A.submatrix e e).IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hB.eigenvalues k) = ∑ k, f (hA.eigenvalues k) := by
  rw [sum_eigenvalues_eq_re_trace, sum_eigenvalues_eq_re_trace, cfc_submatrix e hA hB]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => hA.cfc f i i)

theorem pow_mul_mul_comm (M : Matrix n m ℂ) (N : Matrix m n ℂ) (i : ℕ) :
    (M * N) ^ i * M = M * (N * M) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc (M * N) ^ (i + 1) * M = (M * N) ^ i * M * (N * M) := by
          rw [pow_succ]
          simp only [Matrix.mul_assoc]
      _ = M * (N * M) ^ (i + 1) := by rw [ih, pow_succ, Matrix.mul_assoc]

theorem aeval_mul_mul_comm (M : Matrix n m ℂ) (N : Matrix m n ℂ) (p : ℝ[X]) :
    aeval (M * N) p * M = M * aeval (N * M) p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, pow_mul_mul_comm]

theorem sum_eigenvalues_mul_conjTranspose (M : Matrix n m ℂ) (h₁ : (M * Mᴴ).IsHermitian)
    (h₂ : (Mᴴ * M).IsHermitian) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ k, f (h₁.eigenvalues k) = ∑ k, f (h₂.eigenvalues k) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image h₁.eigenvalues ∪ Finset.univ.image h₂.eigenvalues ∪ {0}) f
  have h0 : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, hp 0 (by simp), hf]
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h0
  rw [sum_eigenvalues_eq_re_trace, sum_eigenvalues_eq_re_trace,
    cfc_eq_aeval _ h₁ (fun k => by simp) hp, cfc_eq_aeval _ h₂ (fun k => by simp) hp]
  congr 1
  simp only [map_mul, aeval_X]
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, aeval_mul_mul_comm,
    ← Matrix.mul_assoc]

end AlgHom

end B0077
